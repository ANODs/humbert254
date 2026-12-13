// Track Z9 — Fast Multithreaded Multi-Prime Extractor for Exact-Z Reconstruction:
//   1. ALL 32 odd weight blocks of I_13 ODD cap<=7 (156 polys total) across 16 primes (~15s on M4 Pro).
//   2. g-invariant subspace (dim 18 in 391 g-orbits!) of I_14 ODD cap<=7 block 26 across 28 primes (~2s!).
//      (Contains the UNIQUE pure-u_4^7 monomial u_0 u_1^2 u_2^2 u_3^2 u_4^7 with ZERO u_5^7, u_6^7, u_7^7!)
//
// Compile & run:
//   g++ -O3 -std=c++17 -pthread extract_exact_i13_i14.cpp -o extract_exact_i13_i14 && ./extract_exact_i13_i14
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <thread>
#include <vector>
using namespace std;

constexpr int N = 240;
constexpr int S = N / 4 + 1;
constexpr int BOUND_ABC = 16;

using ll = int64_t;
using Series = array<int, S>;
using Vec = array<int, 3>;
using Row = vector<int>;
using Mon = array<int, 8>;

const int G_PERM[8] = {0, 2, 3, 1, 4, 6, 7, 5}; // order-3 in F_21 stabilizing {0,1,2,3}, fixing 0 and 4!

Vec A_vec(Vec v) { return {v[2], v[0] + 2 * v[2], v[1] - v[2]}; }
int gram(Vec x, Vec y) {
    return x[0] * (y[0] - y[1] + 2 * y[2])
         + x[1] * (-y[0] + 2 * y[1] - 3 * y[2])
         + x[2] * (2 * y[0] - 3 * y[1] + 6 * y[2]);
}
Vec w_wt[8];
int code(Vec r) { return r[0] + 4 * r[1] + 16 * r[2]; }

Mon apply_perm(const Mon& m, const int p[8]) {
    Mon z{};
    for (int j = 0; j < 8; ++j) z[p[j]] = m[j];
    return z;
}

Mon canon_g_orbit(const Mon& m) {
    Mon m1 = apply_perm(m, G_PERM);
    Mon m2 = apply_perm(m1, G_PERM);
    return min({m, m1, m2});
}

struct ModCtx {
    int P;
    Series th[8];
    inline int mulp(int a, int b) const { return int((ll(a) * b) % P); }
    int powp(int x, ll n) const {
        n %= (P - 1); if (n < 0) n += P - 1;
        int a = 1;
        while (n) { if (n & 1) a = mulp(a, x); x = mulp(x, x); n >>= 1; }
        return a;
    }
    void specialize(int y, int z) {
        for (auto& t : th) t.fill(0);
        for (int a = -BOUND_ABC; a <= BOUND_ABC; ++a)
            for (int b = -BOUND_ABC; b <= BOUND_ABC; ++b) {
                int ab = a * a + b * b;
                if (ab > N) continue;
                for (int c = -BOUND_ABC; c <= BOUND_ABC; ++c) {
                    int n = ab + c * c;
                    if (n > N) continue;
                    Vec x{a + b - c, b + c, c};
                    int j = (x[0] & 1) + 2 * (x[1] & 1) + 4 * (x[2] & 1);
                    int e = gram(x, A_vec(x)), f = gram(x, A_vec(A_vec(x)));
                    int& cell = th[j][n / 4];
                    cell = int((cell + ll(powp(y, e)) * powp(z, f)) % P);
                }
            }
    }
};

struct BlockEchelon {
    int P = 65537, cols = 0, rk = 0;
    vector<Mon> mons;
    vector<Row> piv;
    void reset(int P_) { P = P_; cols = 0; rk = 0; mons.clear(); piv.clear(); }
    inline int mulp(int a, int b) const { return int((ll(a) * b) % P); }
    int powp(int x, ll n) const {
        n %= (P - 1); if (n < 0) n += P - 1;
        int a = 1;
        while (n) { if (n & 1) a = mulp(a, x); x = mulp(x, x); n >>= 1; }
        return a;
    }
    void add(Row& row) {
        if (!cols) { cols = int(row.size()); piv.resize(cols); }
        if (rk == cols) return;
        for (int j = 0; j < cols; ++j) {
            int f = row[j];
            if (!f) continue;
            if (piv[j].empty()) {
                int inv = powp(f, P - 2);
                for (int l = j; l < cols; ++l) row[l] = mulp(row[l], inv);
                piv[j] = std::move(row);
                ++rk;
                return;
            }
            const Row& r = piv[j];
            int negf = P - f;
            for (int l = j; l < cols; ++l) row[l] = int((row[l] + ll(negf) * r[l]) % P);
        }
    }
    // Extract canonical RREF of nullspace (leftmost pivots first!)
    vector<Row> extract_nullspace_rref() {
        for (int j = cols - 1; j >= 0; --j) {
            if (piv[j].empty()) continue;
            for (int i = 0; i < j; ++i) {
                if (piv[i].empty()) continue;
                int f = piv[i][j];
                if (!f) continue;
                int negf = P - f;
                for (int l = j; l < cols; ++l)
                    piv[i][l] = int((piv[i][l] + ll(negf) * piv[j][l]) % P);
            }
        }
        vector<int> free_cols;
        for (int j = 0; j < cols; ++j) if (piv[j].empty()) free_cols.push_back(j);
        int nul = int(free_cols.size());
        vector<Row> mat;
        mat.reserve(nul);
        for (int fc : free_cols) {
            Row v(cols, 0);
            v[fc] = 1;
            for (int j = 0; j < cols; ++j)
                if (!piv[j].empty() && piv[j][fc] != 0) v[j] = P - piv[j][fc];
            mat.push_back(std::move(v));
        }
        // Canonical RREF of `mat` (nul x cols)
        int r = 0;
        for (int c = 0; c < cols && r < nul; ++c) {
            int p_idx = -1;
            for (int i = r; i < nul; ++i) if (mat[i][c]) { p_idx = i; break; }
            if (p_idx == -1) continue;
            if (p_idx != r) swap(mat[r], mat[p_idx]);
            int inv = powp(mat[r][c], P - 2);
            for (int l = c; l < cols; ++l) mat[r][l] = mulp(mat[r][l], inv);
            for (int i = 0; i < nul; ++i) {
                if (i == r || !mat[i][c]) continue;
                int negf = P - mat[i][c];
                for (int l = c; l < cols; ++l)
                    mat[i][l] = int((mat[i][l] + ll(negf) * mat[r][l]) % P);
            }
            ++r;
        }
        return mat;
    }
};

// 1. Extract g-invariant subspace of I_14 ODD cap<=7 block 26 (391 g-orbits, dim 18!) for one prime P!
void run_i14_b26_ginv_prime(int P, const vector<Mon>& orb_reps, const map<Mon, int>& m2orb) {
    ModCtx ctx{P};
    int n_orb = int(orb_reps.size());
    BlockEchelon be;
    be.reset(P);
    be.mons = orb_reps;
    array<Row, S> rows;
    int lim_b = (N - (26 % 4)) / 4;

    Mon cur_mon{};
    auto dfs = [&](auto& self, int d, int first, int u47_deg, Vec r, const Series& s) -> void {
        if (d == 14) {
            if ((u47_deg & 1) != 1) return;
            if (code(r) != 26) return;
            int oi = m2orb.at(cur_mon);
            for (int i = 0; i <= lim_b; ++i) {
                int& cell = rows[i][oi];
                cell += s[i];
                if (cell >= P) cell -= P;
            }
            return;
        }
        int rem = 14 - d;
        for (int j = first; j < 8; ++j) {
            int nu47 = u47_deg + (j >= 4 ? 1 : 0);
            if (nu47 > 7) continue;
            if (j >= 4 && u47_deg + rem > 7) break;
            Vec t;
            for (int u = 0; u < 3; ++u) t[u] = (r[u] + w_wt[j][u]) % 4;
            int carry = (r[0] + w_wt[j][0]) / 4;
            int lim = (N - t[0]) / 4;
            Series out{};
            for (int k = carry; k <= lim; ++k) {
                ll v = 0;
                for (int h = 0; h <= k - carry; ++h) v += ll(s[h]) * ctx.th[j][k - carry - h];
                out[k] = int(v % P);
            }
            cur_mon[j]++;
            self(self, d + 1, j, nu47, t, out);
            cur_mon[j]--;
        }
    };

    for (int it = 1; it <= 22; ++it) {
        ctx.specialize(it + 1, it * it + it + 11);
        for (int i = 0; i <= lim_b; ++i) rows[i].assign(n_orb, 0);
        Series one{}; one[0] = 1;
        dfs(dfs, 0, 0, 0, {0, 0, 0}, one);
        for (int i = 0; i <= lim_b; ++i) be.add(rows[i]);
    }
    int nul = be.cols - be.rk;
    assert(nul == 18);
    auto rref = be.extract_nullspace_rref();

    // Write binary/compact text dump for this prime
    ofstream out("output/i14_b26_ginv_p" + to_string(P) + ".txt");
    out << P << " " << n_orb << " " << nul << "\n";
    for (int j = 0; j < n_orb; ++j)
        for (int k = 0; k < 8; ++k) out << orb_reps[j][k] << (k == 7 ? '\n' : ' ');
    for (const auto& v : rref)
        for (int j = 0; j < n_orb; ++j) out << v[j] << (j + 1 == n_orb ? '\n' : ' ');
}

// 2. Extract ALL 32 odd blocks of I_13 ODD cap<=7 for one prime P!
void run_i13_all_prime(int P) {
    ModCtx ctx{P};
    BlockEchelon be[64];
    for (int b = 0; b < 64; ++b) be[b].reset(P);
    array<Row, S> blk_rows[64];
    Mon cur_mon{};
    bool record_mons = true;

    auto dfs = [&](auto& self, int d, int first, int u47_deg, Vec r, const Series& s) -> void {
        if (d == 13) {
            if ((u47_deg & 1) != 1) return;
            int b = code(r);
            if (record_mons) be[b].mons.push_back(cur_mon);
            int lim = (N - r[0]) / 4;
            for (int i = 0; i <= lim; ++i) blk_rows[b][i].push_back(s[i]);
            return;
        }
        int rem = 13 - d;
        for (int j = first; j < 8; ++j) {
            int nu47 = u47_deg + (j >= 4 ? 1 : 0);
            if (nu47 > 7) continue;
            if (j >= 4 && u47_deg + rem > 7) break;
            Vec t;
            for (int u = 0; u < 3; ++u) t[u] = (r[u] + w_wt[j][u]) % 4;
            int carry = (r[0] + w_wt[j][0]) / 4;
            int lim = (N - t[0]) / 4;
            Series out{};
            for (int k = carry; k <= lim; ++k) {
                ll v = 0;
                for (int h = 0; h <= k - carry; ++h) v += ll(s[h]) * ctx.th[j][k - carry - h];
                out[k] = int(v % P);
            }
            cur_mon[j]++;
            self(self, d + 1, j, nu47, t, out);
            cur_mon[j]--;
        }
    };

    for (int it = 1; it <= 20; ++it) {
        ctx.specialize(it + 1, it * it + it + 11);
        Series one{}; one[0] = 1;
        dfs(dfs, 0, 0, 0, {0, 0, 0}, one);
        record_mons = false;
        for (int b = 0; b < 64; ++b) {
            int lim = (N - (b % 4)) / 4;
            for (int k = 0; k <= lim; ++k) {
                if (!blk_rows[b][k].empty()) {
                    be[b].add(blk_rows[b][k]);
                    blk_rows[b][k].clear();
                }
            }
        }
    }

    int tot_nul = 0;
    ofstream out("output/i13_all_p" + to_string(P) + ".txt");
    out << P << "\n";
    for (int b = 0; b < 64; ++b) {
        if (be[b].cols == 0) continue;
        int nul = be[b].cols - be[b].rk;
        tot_nul += nul;
        auto rref = be[b].extract_nullspace_rref();
        out << b << " " << be[b].cols << " " << nul << "\n";
        for (int j = 0; j < be[b].cols; ++j)
            for (int k = 0; k < 8; ++k) out << be[b].mons[j][k] << (k == 7 ? '\n' : ' ');
        for (const auto& v : rref)
            for (int j = 0; j < be[b].cols; ++j) out << v[j] << (j + 1 == be[b].cols ? '\n' : ' ');
    }
    assert(tot_nul == 156);
}

int main() {
    auto t0 = chrono::steady_clock::now();
    for (int j = 0; j < 8; ++j) {
        Vec x{j & 1, (j >> 1) & 1, (j >> 2) & 1};
        w_wt[j] = {gram(x, x) & 3, gram(x, A_vec(x)) & 3, gram(x, A_vec(A_vec(x))) & 3};
    }

    // Build g-orbits for I_14 block 26 (put u_0 u_1^2 u_2^2 u_3^2 u_4^7 FIRST so it's pivot 0!)
    vector<Mon> orb_reps;
    map<Mon, int> m2orb;
    Mon m_cur{};
    auto enum_mons14 = [&](auto& self, int d, int first, int u47_deg, Vec r) -> void {
        if (d == 14) {
            if ((u47_deg & 1) != 1 || code(r) != 26) return;
            Mon rep = canon_g_orbit(m_cur);
            if (!m2orb.count(rep)) {
                m2orb[rep] = int(orb_reps.size());
                orb_reps.push_back(rep);
            }
            m2orb[m_cur] = m2orb[rep];
            return;
        }
        int rem = 14 - d;
        for (int j = first; j < 8; ++j) {
            int nu47 = u47_deg + (j >= 4 ? 1 : 0);
            if (nu47 > 7) continue;
            if (j >= 4 && u47_deg + rem > 7) break;
            Vec t; for (int u = 0; u < 3; ++u) t[u] = (r[u] + w_wt[j][u]) % 4;
            m_cur[j]++;
            self(self, d + 1, j, nu47, t);
            m_cur[j]--;
        }
    };
    enum_mons14(enum_mons14, 0, 0, 0, {0, 0, 0});
    cout << "I_14 b26 g-orbits: " << orb_reps.size() << " (total mons=" << m2orb.size() << ")\n" << flush;

    // 32 primes just below 65537 (each ~16 bits -> 32 primes = 512 bits > 10^{154}!)
    vector<int> primes32 = {
        65537, 65521, 65519, 65497, 65479, 65449, 65447, 65437,
        65423, 65419, 65413, 65393, 65381, 65371, 65357, 65353,
        65327, 65323, 65309, 65293, 65287, 65269, 65267, 65257,
        65239, 65213, 65203, 65183, 65179, 65173, 65171, 65167
    };

    // Part A: Run 32 primes for I_14 b26 g-invariant (dim 18 in 391 g-orbits) in parallel (8 threads)!
    {
        auto ta = chrono::steady_clock::now();
        size_t next_idx = 0;
        mutex mtx;
        vector<thread> workers;
        for (int th = 0; th < 8; ++th) {
            workers.emplace_back([&]() {
                while (true) {
                    size_t idx;
                    { lock_guard<mutex> lk(mtx); if (next_idx >= primes32.size()) break; idx = next_idx++; }
                    run_i14_b26_ginv_prime(primes32[idx], orb_reps, m2orb);
                }
            });
        }
        for (auto& w : workers) w.join();
        cout << "Part A (I_14 b26 g-inv, 32 primes) DONE in "
             << chrono::duration<double>(chrono::steady_clock::now() - ta).count() << "s\n" << flush;
    }

    // Part B: Run 14 primes for ALL 32 odd blocks of I_13 ODD cap<=7 in parallel (8 threads)!
    // (14 primes -> M ~ 10^{67}, sqrt(M/2) ~ 10^{33}, way above the 58-bit ~ 10^{17} RREF denominators!)
    {
        auto tb = chrono::steady_clock::now();
        size_t next_idx = 0;
        size_t n_i13_primes = 14;
        mutex mtx;
        vector<thread> workers;
        for (int th = 0; th < 8; ++th) {
            workers.emplace_back([&]() {
                while (true) {
                    size_t idx;
                    { lock_guard<mutex> lk(mtx); if (next_idx >= n_i13_primes) break; idx = next_idx++; }
                    run_i13_all_prime(primes32[idx]);
                }
            });
        }
        for (auto& w : workers) w.join();
        cout << "Part B (I_13 ALL 32 odd blocks, 14 primes) DONE in "
             << chrono::duration<double>(chrono::steady_clock::now() - tb).count() << "s\n" << flush;
    }

    cout << "ALL EXTRACTIONS DONE in "
         << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s\n";
    return 0;
}
