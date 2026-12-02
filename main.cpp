#include <algorithm>
#include <cctype>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <optional>
#include <vector>

namespace fs = std::filesystem;

struct RefLocation {
    std::string file;
    int line{0};
};

struct SymbolEntry {
    std::string name;
    uint32_t address{0};
    std::string defined_file;
    int defined_line{0};
    int ref_count{0};
    std::vector<RefLocation> refs;
};

struct FunctionInfo {
    std::string name;
    uint32_t start_addr{0};
    uint32_t end_addr{0}; // Half-open [start_addr, end_addr) when inferred from next func or range end
    std::string file;
    int line{0};
    std::set<std::string> called_by; // Functions that reference/call this function
    std::set<std::string> calls;     // Functions in range that this function references
};

class XRefCallAnalyzer {
public:
    bool load_xref(const std::string& xref_path) {
        std::ifstream in(xref_path);
        if (!in.is_open()) {
            std::cerr << "Error: cannot open XREF file: " << xref_path << "\n";
            return false;
        }

        symbols_.clear();
        std::string line;
        bool in_table = false;
        SymbolEntry current;

        while (std::getline(in, line)) {
            while (!line.empty() && (line.back() == '\r' || line.back() == '\n')) {
                line.pop_back();
            }

            if (line.rfind("Symbol", 0) == 0 || line.rfind("---", 0) == 0) {
                in_table = true;
                continue;
            }
            if (!in_table || is_blank(line)) {
                continue;
            }

            bool starts_new_symbol = !std::isspace(static_cast<unsigned char>(line[0]));
            if (starts_new_symbol) {
                if (!current.name.empty()) {
                    symbols_.push_back(current);
                    current = SymbolEntry{};
                }

                std::istringstream iss(line);
                std::string val_str, def_str, refs_str;
                if (!(iss >> current.name >> val_str >> def_str >> refs_str)) {
                    continue;
                }

                current.address = parse_hex(val_str);
                current.ref_count = parse_int(refs_str);
                parse_file_line(def_str, "", current.defined_file, current.defined_line);

                std::string rest;
                std::getline(iss, rest);
                parse_ref_list(rest, current.defined_file, current.refs);
            } else if (!current.name.empty()) {
                parse_ref_list(line, current.defined_file, current.refs);
            }
        }

        if (!current.name.empty()) {
            symbols_.push_back(current);
        }

        index_symbols_by_location();
        return true;
    }

    // Loads .asm files from base_dir (or current dir) to map file:line -> approximate address
    void index_source_lines(const fs::path& base_dir = ".") {
        line_to_addr_.clear();
        std::set<std::string> files_to_scan;

        for (const auto& sym : symbols_) {
            if (!sym.defined_file.empty()) {
                files_to_scan.insert(sym.defined_file);
            }
            for (const auto& r : sym.refs) {
                if (!r.file.empty()) {
                    files_to_scan.insert(r.file);
                }
            }
        }

        for (const auto& fname : files_to_scan) {
            fs::path full = fs::exists(base_dir / fname) ? (base_dir / fname) : fs::path(fname);
            std::ifstream src(full);
            if (!src.is_open()) continue;

            std::string line;
            int line_no = 0;
            uint32_t current_pc = 0;
            bool has_pc = false;

            while (std::getline(src, line)) {
                ++line_no;
                std::string trimmed = trim(line);
                if (trimmed.empty() || trimmed[0] == ';') {
                    if (has_pc) line_to_addr_[{fname, line_no}] = current_pc;
                    continue;
                }

                // Check if a known symbol is defined or referenced on this line
                auto loc_it = loc_to_symbol_addr_.find({fname, line_no});
                if (loc_it != loc_to_symbol_addr_.end()) {
                    current_pc = loc_it->second;
                    has_pc = true;
                }

                // Look for explicit hex origin like "* = $8000" or ".org $8000" or "org $8000"
                if (auto org_addr = extract_org_address(trimmed)) {
                    current_pc = *org_addr;
                    has_pc = true;
                }

                if (has_pc) {
                    line_to_addr_[{fname, line_no}] = current_pc;
                }
            }
        }
    }

    // Builds functions inside [start_addr, end_addr] and resolves callers
    std::vector<FunctionInfo> build_call_graph(uint32_t start_addr, uint32_t end_addr) {
        if (start_addr > end_addr) {
            std::swap(start_addr, end_addr);
        }

        // Collect candidate functions in [start_addr, end_addr]
        std::vector<FunctionInfo> funcs;
        for (const auto& sym : symbols_) {
            if (sym.address >= start_addr && sym.address <= end_addr) {
                FunctionInfo fn;
                fn.name = sym.name;
                fn.start_addr = sym.address;
                fn.end_addr = end_addr;
                fn.file = sym.defined_file;
                fn.line = sym.defined_line;
                funcs.push_back(fn);
            }
        }

        std::sort(funcs.begin(), funcs.end(), [](const FunctionInfo& a, const FunctionInfo& b) {
            if (a.start_addr != b.start_addr) return a.start_addr < b.start_addr;
            return a.name < b.name;
        });

        // Deduplicate same-address labels while keeping primary name
        for (size_t i = 0; i < funcs.size(); ++i) {
            if (i + 1 < funcs.size() && funcs[i + 1].start_addr > funcs[i].start_addr) {
                funcs[i].end_addr = funcs[i + 1].start_addr;
            }
        }

        std::map<std::string, size_t> name_to_idx;
        for (size_t i = 0; i < funcs.size(); ++i) {
            name_to_idx[funcs[i].name] = i;
        }

        // For each target function in range, inspect its references and find the caller function
        for (const auto& sym : symbols_) {
            auto target_it = name_to_idx.find(sym.name);
            if (target_it == name_to_idx.end()) continue; // Not a function in [start_addr, end_addr]

            size_t callee_idx = target_it->second;
            for (const auto& ref : sym.refs) {
                std::string caller_name = resolve_caller_function(ref, funcs, start_addr, end_addr);
                if (!caller_name.empty() && caller_name != funcs[callee_idx].name) {
                    funcs[callee_idx].called_by.insert(caller_name);
                    auto caller_it = name_to_idx.find(caller_name);
                    if (caller_it != name_to_idx.end()) {
                        funcs[caller_it->second].calls.insert(funcs[callee_idx].name);
                    }
                }
            }
        }

        return funcs;
    }

    static void print_callers_report(const std::vector<FunctionInfo>& funcs, uint32_t start_addr, uint32_t end_addr) {
        std::cout << "\n=== Functions in Range $" << std::hex << std::uppercase
                  << std::setw(4) << std::setfill('0') << start_addr
                  << " .. $" << std::setw(4) << std::setfill('0') << end_addr
                  << std::dec << " ===\n";

        for (const auto& fn : funcs) {
            std::cout << "\nFunction: " << fn.name
                      << " ($" << std::hex << std::uppercase << std::setw(4) << std::setfill('0') << fn.start_addr << std::dec << ")"
                      << " [" << fn.file << ":" << fn.line << "]\n";

            std::cout << "  Called by: ";
            if (fn.called_by.empty()) {
                std::cout << "(none detected in range)";
            } else {
                bool first = true;
                for (const auto& caller : fn.called_by) {
                    if (!first) std::cout << ", ";
                    std::cout << caller;
                    first = false;
                }
            }
            std::cout << "\n";
        }
    }

private:
    std::vector<SymbolEntry> symbols_;
    std::map<std::pair<std::string, int>, uint32_t> loc_to_symbol_addr_;
    std::map<std::pair<std::string, int>, uint32_t> line_to_addr_;

    void index_symbols_by_location() {
        loc_to_symbol_addr_.clear();
        for (const auto& sym : symbols_) {
            if (!sym.defined_file.empty() && sym.defined_line > 0) {
                loc_to_symbol_addr_[{sym.defined_file, sym.defined_line}] = sym.address;
            }
        }
    }

    std::string resolve_caller_function(const RefLocation& ref,
                                       const std::vector<FunctionInfo>& funcs,
                                       uint32_t start_addr,
                                       uint32_t end_addr) const {
        if (funcs.empty()) return "";

        // 1. Direct line-to-address lookup from scanned .asm source
        auto it = line_to_addr_.find({ref.file, ref.line});
        if (it != line_to_addr_.end()) {
            uint32_t addr = it->second;
            if (addr >= start_addr && addr <= end_addr) {
                const FunctionInfo* match = nullptr;
                for (const auto& fn : funcs) {
                    if (addr >= fn.start_addr && addr < fn.end_addr) {
                        match = &fn;
                    }
                }
                if (match) return match->name;
            }
        }

        // 2. Fallback: find closest defined symbol in the same file at or before ref.line
        int best_line = -1;
        std::string best_sym;
        for (const auto& sym : symbols_) {
            if (sym.defined_file == ref.file &&
                sym.defined_line > 0 &&
                sym.defined_line <= ref.line &&
                sym.defined_line > best_line &&
                sym.address >= start_addr &&
                sym.address <= end_addr) {
                best_line = sym.defined_line;
                best_sym = sym.name;
            }
        }
        return best_sym;
    }

    static bool is_blank(const std::string& s) {
        return s.find_first_not_of(" \t\r\n") == std::string::npos;
    }

    static std::string trim(const std::string& s) {
        size_t a = s.find_first_not_of(" \t\r\n");
        if (a == std::string::npos) return "";
        size_t b = s.find_last_not_of(" \t\r\n");
        return s.substr(a, b - a + 1);
    }

    static int parse_int(const std::string& s) {
        try {
            auto pos = s.find_first_of("0123456789+-");
            if (pos == std::string::npos) return 0;
            return std::stoi(s.substr(pos));
        } catch (...) {
            return 0;
        }
    }

    static uint32_t parse_hex(const std::string& s) {
        std::string cleaned = trim(s);
        if (!cleaned.empty() && cleaned[0] == '$') {
            cleaned.erase(0, 1);
        } else if (cleaned.rfind("0x", 0) == 0 || cleaned.rfind("0X", 0) == 0) {
            cleaned.erase(0, 2);
        }
        if (cleaned.empty()) return 0;
        try {
            return static_cast<uint32_t>(std::stoul(cleaned, nullptr, 16));
        } catch (...) {
            return 0;
        }
    }

    static void parse_file_line(const std::string& token,
                               const std::string& default_file,
                               std::string& out_file,
                               int& out_line) {
        auto colon = token.find(':');
        if (colon != std::string::npos) {
            out_file = trim(token.substr(0, colon));
            out_line = parse_int(token.substr(colon + 1));
        } else {
            out_file = default_file;
            out_line = parse_int(token);
        }
    }

    static void parse_ref_list(const std::string& text,
                               const std::string& default_file,
                               std::vector<RefLocation>& out_refs) {
        std::istringstream iss(text);
        std::string item;
        while (std::getline(iss, item, ',')) {
            item = trim(item);
            if (item.empty()) continue;
            RefLocation loc;
            parse_file_line(item, default_file, loc.file, loc.line);
            if (loc.line > 0) {
                out_refs.push_back(loc);
            }
        }
    }

    static std::optional<uint32_t> extract_org_address(const std::string& trimmed) {
        auto dollar = trimmed.find('$');
        if (dollar == std::string::npos) return std::nullopt;
        if (trimmed.find("*=", 0) == std::string::npos &&
            trimmed.find("* =", 0) == std::string::npos &&
            trimmed.find(".org", 0) == std::string::npos &&
            trimmed.find("org ", 0) == std::string::npos) {
            return std::nullopt;
        }
        size_t start = dollar + 1;
        size_t end = start;
        while (end < trimmed.size() && std::isxdigit(static_cast<unsigned char>(trimmed[end]))) {
            ++end;
        }
        if (end == start) return std::nullopt;
        return parse_hex(trimmed.substr(start, end - start));
    }
};

int main(int argc, char* argv[]) {
    if (argc < 4) {
        std::cerr << "Usage: " << argv[0] << " <Xref.txt> <start_hex> <end_hex> [asm_dir]\n"
                  << "Example: " << argv[0] << " Xref.txt 0800 2000 .\n";
        return 1;
    }

    const std::string xref_path = argv[1];
    const uint32_t start_addr = static_cast<uint32_t>(std::stoul(argv[2], nullptr, 16));
    const uint32_t end_addr = static_cast<uint32_t>(std::stoul(argv[3], nullptr, 16));
    const fs::path asm_dir = (argc >= 5) ? fs::path(argv[4]) : fs::path(".");

    XRefCallAnalyzer analyzer;
    if (!analyzer.load_xref(xref_path)) {
        return 1;
    }

    analyzer.index_source_lines(asm_dir);
    auto funcs = analyzer.build_call_graph(start_addr, end_addr);
    XRefCallAnalyzer::print_callers_report(funcs, start_addr, end_addr);

    return 0;
}
