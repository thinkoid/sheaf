#pragma once

#include <ostream>
#include <string>
#include <string_view>
#include <vector>

#include "xf/support/source_map.hh"
#include "xf/support/types.hh"

namespace xf {

enum class diag_level_t : u8 {
    note,
    warning,
    error,
    fatal,
};

struct diag_record_t {
    diag_level_t level;
    span_t       span;
    std::string  message;
};

class diag_engine_t {
public:
    explicit diag_engine_t(const source_map_t& sm, std::ostream* out = nullptr) noexcept;

    void set_output(std::ostream* out) noexcept { m_out = out; }
    void set_capture(bool on) noexcept { m_capture = on; }
    void set_show_snippets(bool on) noexcept { m_show_snippets = on; }
    void set_warnings_as_errors(bool on) noexcept { m_warnings_as_errors = on; }

    void emit(diag_level_t level, span_t span, std::string_view message);

    void note(span_t span, std::string_view message) { emit(diag_level_t::note, span, message); }
    void warning(span_t span, std::string_view message) { emit(diag_level_t::warning, span, message); }
    void error(span_t span, std::string_view message) { emit(diag_level_t::error, span, message); }
    void fatal(span_t span, std::string_view message) { emit(diag_level_t::fatal, span, message); }

    bool has_errors() const noexcept { return m_error_count > 0; }
    u32  error_count() const noexcept { return m_error_count; }
    u32  warning_count() const noexcept { return m_warning_count; }
    u32  note_count() const noexcept { return m_note_count; }

    const std::vector<diag_record_t>& records() const noexcept { return m_records; }
    const std::string&                captured_text() const noexcept { return m_captured; }

    void clear() noexcept;

private:
    const source_map_t&        m_sm;
    std::ostream*              m_out                = nullptr;
    bool                       m_capture            = false;
    bool                       m_show_snippets      = true;
    bool                       m_warnings_as_errors = false;
    u32                        m_error_count        = 0;
    u32                        m_warning_count      = 0;
    u32                        m_note_count         = 0;
    std::vector<diag_record_t> m_records;
    std::string                m_captured;
};

} // namespace xf
