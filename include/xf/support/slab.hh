#pragma once

#include <cstddef>

#include "xf/support/types.hh"

namespace xf {

inline constexpr std::size_t slab_step        = 16u;
inline constexpr std::size_t slab_class_count = 64u;
inline constexpr std::size_t slab_max_size    = slab_step * slab_class_count;

void* slab_alloc(std::size_t size) noexcept;
void  slab_free(void* ptr, std::size_t size) noexcept;

struct slab_stats_t {
    std::size_t active_allocs;
    std::size_t chunk_count;
    std::size_t bytes_mapped;
};

slab_stats_t slab_thread_stats() noexcept;

} // namespace xf
