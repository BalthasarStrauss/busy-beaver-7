// verify_all_far.cpp — Standalone, zero-shared-code verifier for BB(7) NONHALT_FAR certificates.
// Verifies for every certificate line (plain JSONL, pipe from `gzip -dc`):
//   1. Exact char-for-char membership in the official holdout list (0 duplicates).
//   2. Total DFA validity: v0 == 0, delta[0][0] == 0, all targets in 0..V-1.
//   3. Exact blank-tape simulation for `warmup` steps (must NOT halt).
//   4. Full unbounded Pre* NFA saturation on (Q x {0,1} x V) U {p_acc} and exact check
//      that (q_W, s_W, d(R_W)) reading L_W^rev followed by 0^* does NOT reach any accepting state.
//
// Build: g++ -O3 -pthread -std=c++17 verify_all_far.cpp -o verify_all_far
// Run:   gzip -dc bb7_nonhalt_far_8492_certs.jsonl.gz | ./verify_all_far <holdouts.txt> --threads 8

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

struct Trans { int w, d, nq; bool halt; };

static bool parse_tm7(const std::string& s, std::array<std::array<Trans, 2>, 7>& T) {
    if (s.size() != 48) return false;
    for (int q = 0; q < 7; ++q) {
        if (q > 0 && s[q * 7 - 1] != '_') return false;
        for (int b = 0; b < 2; ++b) {
            int o = q * 7 + b * 3;
            char wc = s[o], dc = s[o + 1], nc = s[o + 2];
            if (wc == '-' && dc == '-' && nc == '-') {
                T[q][b] = {0, 0, -1, true};
            } else {
                if ((wc != '0' && wc != '1') || (dc != 'L' && dc != 'R')) return false;
                if (nc == 'Z' || nc == 'H' || nc == '-') T[q][b] = {wc - '0', dc == 'L' ? -1 : 1, -1, true};
                else if (nc >= 'A' && nc <= 'G') T[q][b] = {wc - '0', dc == 'L' ? -1 : 1, nc - 'A', false};
                else return false;
            }
        }
    }
    return true;
}

static std::string extract_str(const std::string& j, const std::string& key) {
    std::string pat = "\"" + key + "\":\"";
    size_t p = j.find(pat);
    if (p == std::string::npos) return "";
    p += pat.size();
    size_t e = j.find('"', p);
    return (e == std::string::npos) ? "" : j.substr(p, e - p);
}

static bool extract_bool(const std::string& j, const std::string& key, bool& out) {
    std::string pat = "\"" + key + "\":";
    size_t p = j.find(pat);
    if (p == std::string::npos) return false;
    p += pat.size();
    while (p < j.size() && j[p] == ' ') ++p;
    if (j.compare(p, 4, "true") == 0) { out = true; return true; }
    if (j.compare(p, 5, "false") == 0) { out = false; return true; }
    return false;
}

static bool extract_u64(const std::string& j, const std::string& key, uint64_t& out) {
    std::string pat = "\"" + key + "\":";
    size_t p = j.find(pat);
    if (p == std::string::npos) return false;
    p += pat.size();
    while (p < j.size() && j[p] == ' ') ++p;
    size_t e = p;
    while (e < j.size() && j[e] >= '0' && j[e] <= '9') ++e;
    if (e == p) return false;
    out = std::stoull(j.substr(p, e - p));
    return true;
}

static bool extract_delta(const std::string& j, std::vector<std::array<int, 2>>& delta) {
    delta.clear();
    std::string pat = "\"delta\":[";
    size_t p = j.find(pat);
    if (p == std::string::npos) return false;
    p += pat.size();
    while (p < j.size()) {
        while (p < j.size() && (j[p] == ' ' || j[p] == ',')) ++p;
        if (p < j.size() && j[p] == ']') return !delta.empty();
        if (p >= j.size() || j[p] != '[') return false;
        ++p;
        auto parse_int = [&]() -> int {
            while (p < j.size() && j[p] == ' ') ++p;
            int v = 0; bool any = false;
            while (p < j.size() && j[p] >= '0' && j[p] <= '9') { v = v * 10 + (j[p++] - '0'); any = true; }
            return any ? v : -1;
        };
        int d0 = parse_int();
        if (p >= j.size() || j[p++] != ',') return false;
        int d1 = parse_int();
        while (p < j.size() && j[p] == ' ') ++p;
        if (p >= j.size() || j[p++] != ']') return false;
        if (d0 < 0 || d1 < 0) return false;
        delta.push_back({d0, d1});
    }
    return false;
}

static bool verify_cert(const std::string& line, std::string& tm_out, std::string& err_out) {
    tm_out = extract_str(line, "tm");
    std::array<std::array<Trans, 2>, 7> T{};
    if (!parse_tm7(tm_out, T)) { err_out = "bad_tm"; return false; }
    bool mirrored = false;
    if (!extract_bool(line, "mirrored", mirrored)) { err_out = "missing_mirrored"; return false; }
    uint64_t warmup = 0, v0 = 999999;
    if (!extract_u64(line, "warmup", warmup)) { err_out = "missing_warmup"; return false; }
    if (!extract_u64(line, "v0", v0) || v0 != 0) { err_out = "bad_v0"; return false; }
    std::vector<std::array<int, 2>> delta;
    if (!extract_delta(line, delta)) { err_out = "bad_delta"; return false; }
    int V = (int)delta.size();
    if (delta[0][0] != 0) { err_out = "delta_0_0_not_0"; return false; }
    for (int v = 0; v < V; ++v) {
        if (delta[v][0] < 0 || delta[v][0] >= V || delta[v][1] < 0 || delta[v][1] >= V) {
            err_out = "delta_oob"; return false;
        }
    }

    // Apply mirror if requested
    if (mirrored) {
        for (int q = 0; q < 7; ++q)
            for (int b = 0; b < 2; ++b)
                if (!T[q][b].halt) T[q][b].d = -T[q][b].d;
    }

    // 1. Blank-tape simulation for `warmup` steps
    std::vector<uint8_t> tape(16384, 0);
    int off = 8192, head = 0, q = 0, min_u = 0, max_u = 0;
    for (uint64_t step = 0; step < warmup; ++step) {
        int idx = head + off;
        if (idx < 0 || idx >= (int)tape.size()) {
            int grow = std::max(8192, (int)tape.size() / 2);
            if (idx < 0) {
                std::vector<uint8_t> nt(tape.size() + grow, 0);
                std::copy(tape.begin(), tape.end(), nt.begin() + grow);
                tape.swap(nt); off += grow;
            } else tape.resize(tape.size() + grow, 0);
            idx = head + off;
        }
        const Trans& tr = T[q][tape[idx]];
        if (tr.halt) { err_out = "halted_in_warmup"; return false; }
        tape[idx] = (uint8_t)tr.w;
        if (tr.w) { if (head < min_u) min_u = head; if (head > max_u) max_u = head; }
        head += tr.d;
        q = tr.nq;
    }
    int cur_s = tape[head + off];
    std::vector<uint8_t> L, R;
    for (int p = head - 1; p >= min_u; --p) L.push_back(tape[p + off]);
    for (int p = head + 1; p <= max_u; ++p) R.push_back(tape[p + off]);

    // 2. Full unbounded Pre* NFA saturation on Q x {0,1} x V + {p_acc}
    int N = 14 * V + 1, p_acc = 14 * V;
    int W = (N + 63) / 64;
    std::vector<uint64_t> e0((size_t)N * W, 0), e1((size_t)N * W, 0);
    std::vector<uint8_t> acc(N, 0);
    auto set_bit = [&](std::vector<uint64_t>& E, int p, int r) {
        E[(size_t)p * W + (r >> 6)] |= (1ULL << (r & 63));
    };
    acc[p_acc] = 1; set_bit(e0, p_acc, p_acc); set_bit(e1, p_acc, p_acc);

    struct RRule { int q, s, w, qn; };
    std::vector<RRule> rrules;
    for (int qi = 0; qi < 7; ++qi) {
        for (int s = 0; s < 2; ++s) {
            const Trans& tr = T[qi][s];
            if (tr.halt) {
                for (int v = 0; v < V; ++v) {
                    int p = (qi * 2 + s) * V + v;
                    acc[p] = 1; set_bit(e0, p, p_acc); set_bit(e1, p, p_acc);
                }
            } else if (tr.d == -1) {
                for (int v = 0; v < V; ++v) {
                    int p = (qi * 2 + s) * V + v;
                    int vn = delta[v][tr.w];
                    set_bit(e0, p, (tr.nq * 2 + 0) * V + vn);
                    set_bit(e1, p, (tr.nq * 2 + 1) * V + vn);
                }
            } else {
                rrules.push_back({qi, s, tr.w, tr.nq});
            }
        }
    }

    // Unbounded fixpoint (mathematically guaranteed to terminate: finite monotone lattice!)
    bool changed = true;
    while (changed) {
        changed = false;
        for (const auto& rr : rrules) {
            const auto& Esrc = rr.w ? e1 : e0;
            for (int vn = 0; vn < V; ++vn) {
                for (int sn = 0; sn < 2; ++sn) {
                    int p = (rr.q * 2 + rr.s) * V + delta[vn][sn];
                    int pp = (rr.qn * 2 + sn) * V + vn;
                    const uint64_t* sp = Esrc.data() + (size_t)pp * W;
                    uint64_t* d0 = e0.data() + (size_t)p * W;
                    uint64_t* d1 = e1.data() + (size_t)p * W;
                    for (int sw = 0; sw < W; ++sw) {
                        uint64_t m = sp[sw];
                        while (m) {
                            int bit = __builtin_ctzll(m); m &= m - 1;
                            int r = (sw << 6) + bit;
                            if (!acc[p] && acc[r]) { acc[p] = 1; changed = true; }
                            const uint64_t* s0 = e0.data() + (size_t)r * W;
                            const uint64_t* s1 = e1.data() + (size_t)r * W;
                            for (int ww = 0; ww < W; ++ww) {
                                uint64_t n0 = d0[ww] | s0[ww]; if (n0 != d0[ww]) { d0[ww] = n0; changed = true; }
                                uint64_t n1 = d1[ww] | s1[ww]; if (n1 != d1[ww]) { d1[ww] = n1; changed = true; }
                            }
                        }
                    }
                }
            }
        }
    }

    // 3. Evaluate reachability from (q_W, s_W, delta(R_W)) reading L_W^rev followed by 0^*
    int v_init = 0;
    for (auto it = R.rbegin(); it != R.rend(); ++it) v_init = delta[v_init][*it];
    int p_init = (q * 2 + cur_s) * V + v_init;

    std::vector<uint64_t> cur(W, 0), nxt(W, 0);
    cur[p_init >> 6] |= 1ULL << (p_init & 63);
    for (uint8_t b : L) {
        std::fill(nxt.begin(), nxt.end(), 0);
        const auto& E = b ? e1 : e0;
        for (int w = 0; w < W; ++w) {
            uint64_t m = cur[w];
            while (m) {
                int bit = __builtin_ctzll(m); m &= m - 1;
                int p = (w << 6) + bit;
                if (acc[p]) { err_out = "reaches_halt_on_L"; return false; }
                const uint64_t* sp = E.data() + (size_t)p * W;
                for (int ww = 0; ww < W; ++ww) nxt[ww] |= sp[ww];
            }
        }
        cur.swap(nxt);
    }
    std::vector<uint64_t> front = cur, seen = cur;
    while (true) {
        std::fill(nxt.begin(), nxt.end(), 0);
        bool any = false;
        for (int w = 0; w < W; ++w) {
            uint64_t m = front[w];
            while (m) {
                any = true;
                int bit = __builtin_ctzll(m); m &= m - 1;
                int p = (w << 6) + bit;
                if (acc[p]) { err_out = "reaches_halt_on_0star"; return false; }
                const uint64_t* sp = e0.data() + (size_t)p * W;
                for (int ww = 0; ww < W; ++ww) nxt[ww] |= sp[ww];
            }
        }
        if (!any) break;
        bool added = false;
        for (int w = 0; w < W; ++w) {
            uint64_t diff = nxt[w] & ~seen[w];
            front[w] = diff; seen[w] |= diff;
            if (diff) added = true;
        }
        if (!added) break;
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: gzip -dc certs.jsonl.gz | %s <holdouts.txt> [--threads T]\n", argv[0]);
        return 1;
    }
    std::string holdouts_path = argv[1];
    int threads = 8;
    for (int i = 2; i < argc; ++i)
        if (std::string(argv[i]) == "--threads" && i + 1 < argc) threads = std::stoi(argv[++i]);

    auto t0 = std::chrono::steady_clock::now();
    std::vector<std::string> lines;
    std::string ln;
    while (std::getline(std::cin, ln)) {
        if (!ln.empty() && ln.back() == '\r') ln.pop_back();
        if (!ln.empty()) lines.push_back(std::move(ln));
    }

    // Extract target TM strings so we only hold a tiny set for exact membership check
    std::unordered_set<std::string> targets, seen_dups, found_in_holdouts;
    size_t dups = 0;
    for (const auto& l : lines) {
        std::string tm = extract_str(l, "tm");
        if (!seen_dups.insert(tm).second) ++dups;
        targets.insert(tm);
    }
    {
        std::ifstream hf(holdouts_path);
        if (!hf) { fprintf(stderr, "Cannot open %s\n", holdouts_path.c_str()); return 1; }
        std::string h;
        while (std::getline(hf, h)) {
            if (!h.empty() && h.back() == '\r') h.pop_back();
            if (targets.count(h)) found_in_holdouts.insert(h);
        }
    }
    size_t missing = targets.size() - found_in_holdouts.size();

    std::atomic<size_t> next{0}, ok{0}, fail{0}, done{0};
    std::mutex mtx;
    std::vector<std::thread> pool;
    for (int ti = 0; ti < threads; ++ti) {
        pool.emplace_back([&]() {
            while (true) {
                size_t i = next.fetch_add(1);
                if (i >= lines.size()) break;
                std::string tm, err;
                if (verify_cert(lines[i], tm, err)) {
                    ok.fetch_add(1);
                } else {
                    fail.fetch_add(1);
                    std::lock_guard<std::mutex> lk(mtx);
                    fprintf(stderr, "FAIL [%zu] %s: %s\n", i, tm.c_str(), err.c_str());
                }
                size_t d = done.fetch_add(1) + 1;
                if (d % 1000 == 0 || d == lines.size()) {
                    std::lock_guard<std::mutex> lk(mtx);
                    fprintf(stderr, "  progress: %zu/%zu (ok=%zu fail=%zu)\n", d, lines.size(), ok.load(), fail.load());
                }
            }
        });
    }
    for (auto& th : pool) th.join();

    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("VERIFY_ALL_FAR: total=%zu unique=%zu dups=%zu missing_from_holdouts=%zu ok=%zu fail=%zu time=%.2fs\n",
           lines.size(), targets.size(), dups, missing, ok.load(), fail.load(), secs);
    return (fail.load() == 0 && dups == 0 && missing == 0) ? 0 : 1;
}
