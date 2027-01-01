#pragma once

#include <algorithm>
#include <atomic>
#include <condition_variable>
#include <cstddef>
#include <mutex>
#include <thread>
#include <vector>

#include "xf/support/types.hh"

namespace xf {

// Persistent worker thread pool for parallel per-function optimization and codegen.
// Calling thread participates in work stealing; nested calls execute inline to avoid deadlock.
class thread_pool_t {
public:
    thread_pool_t() = default;

    ~thread_pool_t() {
        shutdown();
    }

    thread_pool_t(const thread_pool_t&)            = delete;
    thread_pool_t& operator=(const thread_pool_t&) = delete;

    void begin_batch_helping() noexcept {
        std::lock_guard lk(m_mu);
        m_batch_helping = true;
        m_batch_done    = false;
        m_batch_works.clear();
    }

    void finish_batch_helping() noexcept {
        {
            std::lock_guard lk(m_mu);
            m_batch_done = true;
        }
        m_cv.notify_all();
    }

    void end_batch_helping() noexcept {
        std::lock_guard lk(m_mu);
        m_batch_helping = false;
        m_batch_done    = false;
        m_batch_works.clear();
    }

    void help_batch_until_done() {
        bool& in_w    = in_worker_flag();
        bool  prev_in = in_w;
        in_w          = true;
        m_waiting_helpers.fetch_add(1u, std::memory_order_acq_rel);
        for (;;) {
            batch_work_t* work = nullptr;
            {
                std::unique_lock lk(m_mu);
                m_cv.wait(lk, [&]() {
                    if (m_batch_done)
                        return true;
                    for (batch_work_t* w : m_batch_works) {
                        if (w->next->load(std::memory_order_relaxed) < w->count)
                            return true;
                    }
                    return false;
                });
                if (m_batch_done)
                    break;
                std::size_t best_rem = 0u;
                for (batch_work_t* w : m_batch_works) {
                    std::size_t cur = w->next->load(std::memory_order_relaxed);
                    if (cur < w->count && (w->count - cur) > best_rem) {
                        best_rem = w->count - cur;
                        work     = w;
                    }
                }
                if (work == nullptr)
                    continue;
                ++work->active_helpers;
            }

            for (;;) {
                std::size_t idx = work->next->fetch_add(1u, std::memory_order_relaxed);
                if (idx >= work->count)
                    break;
                work->tramp(work->ctx, idx);
            }

            {
                std::lock_guard lk(m_mu);
                if (--work->active_helpers == 0u)
                    m_done_cv.notify_all();
            }
        }
        m_waiting_helpers.fetch_sub(1u, std::memory_order_acq_rel);
        in_w = prev_in;
    }

    template <typename Fn>
    void parallel_for(std::size_t count, u32 max_threads, Fn&& fn) {
        if (count == 0u)
            return;
        bool& in_w = in_worker_flag();
        if (max_threads <= 1u || count < 8u || in_w) {
            for (std::size_t i = 0u; i < count; ++i)
                fn(i);
            return;
        }

        if (m_batch_helping) {
            std::atomic<std::size_t> next_i{0u};
            using fn_t   = std::remove_reference_t<Fn>;
            void* fn_ctx = const_cast<void*>(static_cast<const void*>(&fn));
            batch_work_t work{count, &next_i, &call_tramp<fn_t>, fn_ctx, 0u};
            {
                std::lock_guard lk(m_mu);
                m_batch_works.push_back(&work);
            }
            if (m_waiting_helpers.load(std::memory_order_acquire) > 0u)
                m_cv.notify_all();

            bool prev_in = in_w;
            in_w         = true;
            for (;;) {
                std::size_t idx = next_i.fetch_add(1u, std::memory_order_relaxed);
                if (idx >= count)
                    break;
                fn(idx);
            }
            in_w = prev_in;

            {
                std::unique_lock lk(m_mu);
                auto it = std::find(m_batch_works.begin(), m_batch_works.end(), &work);
                if (it != m_batch_works.end())
                    m_batch_works.erase(it);
                m_done_cv.wait(lk, [&]() { return work.active_helpers == 0u; });
            }
            return;
        }

        u32 want_workers = std::min<u32>(max_threads, static_cast<u32>(count)) - 1u;
        if (want_workers == 0u) {
            for (std::size_t i = 0u; i < count; ++i)
                fn(i);
            return;
        }

        std::unique_lock dispatch_lk(m_dispatch_mu, std::try_to_lock);
        if (!dispatch_lk.owns_lock()) {
            for (std::size_t i = 0u; i < count; ++i)
                fn(i);
            return;
        }
        ensure_workers(want_workers);

        std::atomic<std::size_t> next_i{0u};
        using fn_t   = std::remove_reference_t<Fn>;
        void* fn_ctx = const_cast<void*>(static_cast<const void*>(&fn));

        u32 active_workers = std::min<u32>(want_workers, static_cast<u32>(m_workers.size()));
        {
            std::lock_guard lk(m_mu);
            m_cur_count       = count;
            m_cur_next        = &next_i;
            m_cur_tramp       = &call_tramp<fn_t>;
            m_cur_ctx         = fn_ctx;
            m_pending_workers = active_workers;
            m_target_workers  = active_workers;
            ++m_epoch;
        }
        m_cv.notify_all();

        // Calling thread participates as worker 0.
        bool prev_in = in_w;
        in_w         = true;
        for (;;) {
            std::size_t idx = next_i.fetch_add(1u, std::memory_order_relaxed);
            if (idx >= count)
                break;
            fn(idx);
        }
        in_w = prev_in;

        // Wait for helper workers to finish this epoch.
        {
            std::unique_lock lk(m_mu);
            m_done_cv.wait(lk, [&]() { return m_pending_workers == 0u; });
            m_cur_tramp = nullptr;
            m_cur_ctx   = nullptr;
            m_cur_next  = nullptr;
        }
    }

    static thread_pool_t& global() {
        static thread_pool_t pool;
        return pool;
    }

private:
    template <typename FnT>
    static void call_tramp(void* ctx, std::size_t idx) {
        (*static_cast<FnT*>(ctx))(idx);
    }

    static bool& in_worker_flag() noexcept {
        thread_local bool flag = false;
        return flag;
    }

    void ensure_workers(u32 n) {
        if (m_workers.size() >= n)
            return;
        std::lock_guard lk(m_mu);
        while (m_workers.size() < n) {
            u32 wid = static_cast<u32>(m_workers.size());
            m_workers.emplace_back([this, wid]() { worker_loop(wid); });
        }
    }

    void worker_loop(u32 wid) {
        in_worker_flag() = true;
        u64 seen_ep      = 0u;
        for (;;) {
            void (*tramp)(void*, std::size_t) = nullptr;
            void*                     ctx     = nullptr;
            std::atomic<std::size_t>* next_p  = nullptr;
            std::size_t               count   = 0u;
            bool                      active  = false;
            {
                std::unique_lock lk(m_mu);
                m_cv.wait(lk, [&]() { return m_stop || m_epoch != seen_ep; });
                if (m_stop)
                    return;
                seen_ep = m_epoch;
                if (wid < m_target_workers) {
                    active = true;
                    tramp  = m_cur_tramp;
                    ctx    = m_cur_ctx;
                    next_p = m_cur_next;
                    count  = m_cur_count;
                }
            }
            if (!active)
                continue;

            for (;;) {
                std::size_t idx = next_p->fetch_add(1u, std::memory_order_relaxed);
                if (idx >= count)
                    break;
                tramp(ctx, idx);
            }

            {
                std::lock_guard lk(m_mu);
                if (--m_pending_workers == 0u)
                    m_done_cv.notify_one();
            }
        }
    }

    void shutdown() {
        {
            std::lock_guard lk(m_mu);
            m_stop = true;
        }
        m_cv.notify_all();
        for (std::thread& th : m_workers) {
            if (th.joinable())
                th.join();
        }
        m_workers.clear();
    }

    struct batch_work_t {
        std::size_t               count          = 0u;
        std::atomic<std::size_t>* next           = nullptr;
        void (*tramp)(void*, std::size_t)        = nullptr;
        void*                     ctx            = nullptr;
        u32                       active_helpers = 0u;
    };

    std::mutex                        m_dispatch_mu;
    std::mutex                        m_mu;
    std::condition_variable           m_cv;
    std::condition_variable           m_done_cv;
    std::vector<std::thread>          m_workers;
    u64                               m_epoch           = 0u;
    u32                               m_target_workers  = 0u;
    u32                               m_pending_workers = 0u;
    std::size_t                       m_cur_count       = 0u;
    std::atomic<std::size_t>*         m_cur_next        = nullptr;
    void (*m_cur_tramp)(void*, std::size_t)             = nullptr;
    void*                             m_cur_ctx         = nullptr;
    bool                              m_stop            = false;
    bool                              m_batch_helping   = false;
    bool                              m_batch_done      = false;
    std::atomic<u32>                  m_waiting_helpers{0u};
    std::vector<batch_work_t*>        m_batch_works;
};

} // namespace xf
