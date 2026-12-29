#include "xf/support/diag.hh"

#include <sstream>

namespace xf {

namespace {

std::string_view level_label(diag_level_t level) noexcept {
    switch (level) {
    case diag_level_t::note:    return "note";
    case diag_level_t::warning: return "warning";
    case diag_level_t::error:   return "error";
    case diag_level_t::fatal:   return "fatal error";
    }

    return "error";
}

} // namespace

diag_engine_t::diag_engine_t(const source_map_t& sm, std::ostream* out) noexcept
    : m_sm(sm),
      m_out(out) {}

void diag_engine_t::emit(diag_level_t level, span_t span, std::string_view message) {
    if (level == diag_level_t::warning && m_warnings_as_errors)
        level = diag_level_t::error;

    switch (level) {
    case diag_level_t::note:    ++m_note_count; break;
    case diag_level_t::warning: ++m_warning_count; break;
    case diag_level_t::error:
    case diag_level_t::fatal:   ++m_error_count; break;
    }

    m_records.push_back(diag_record_t{level, span, std::string(message)});

    if (m_out == nullptr && !m_capture)
        return;

    std::ostringstream oss;
    line_col_t         loc = m_sm.resolve(span.begin);

    if (loc.valid()) {
        oss << loc.filename << ':' << loc.line << ':' << loc.col
            << ": " << level_label(level) << ": " << message << '\n';

        if (m_show_snippets) {
            std::string_view line = m_sm.line_text(loc.file_id, loc.line);
            oss << "    " << line << '\n';
            oss << "    ";

            u32 caret_col = loc.col > 0 ? loc.col - 1u : 0u;
            for (u32 i = 0; i < caret_col; ++i) {
                char ch = i < line.size() && line[i] == '\t' ? '\t' : ' ';
                oss << ch;
            }
            oss << '^';

            u32 span_len = span.length();
            if (span_len > 1u) {
                u32 max_tilde = caret_col < line.size()
                                    ? static_cast<u32>(line.size()) - caret_col - 1u
                                    : 0u;
                u32 tildes    = span_len - 1u;
                if (tildes > max_tilde)
                    tildes = max_tilde;
                for (u32 i = 0; i < tildes; ++i)
                    oss << '~';
            }
            oss << '\n';
        }
    } else {
        oss << "xf: " << level_label(level) << ": " << message << '\n';
    }

    std::string formatted = oss.str();
    if (m_capture)
        m_captured += formatted;
    if (m_out != nullptr)
        (*m_out) << formatted;
}

void diag_engine_t::clear() noexcept {
    m_error_count   = 0;
    m_warning_count = 0;
    m_note_count    = 0;
    m_records.clear();
    m_captured.clear();
}

} // namespace xf
