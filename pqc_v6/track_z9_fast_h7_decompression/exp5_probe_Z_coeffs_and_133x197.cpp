// Track Z9 — Experiment 5:
// 1. Test 133 x 197 (132 rows of I_13 ODD cap<=7 + ONLY 1 row of I_14 for u_4^7, ZERO u_5^7,u_6^7,u_7^7!)
//    Verify whether ALL 156 polys of I_13 ODD cap<=7 have ZERO coeffs on u_4^7, u_5^7, u_6^7, u_7^7,
//    and measure exact F_{p^2} muls of 133 x 197!
// 2. Dump ONE odd block (block 58 = w(u_4), wait: check nullity of all 32 odd blocks of I_13 first!)
//    for THREE primes P1=65537, P2=65521, P3=65519 to test exact Z/Q rational reconstruction & coeff size!
//
// Compile & run:
//   g++ -O3 -std=c++17 exp5_probe_Z_coeffs_and_133x197.cpp -o exp5_probe_Z_coeffs_and_133x197 && ./exp5_probe_Z_coeffs_and_133x197
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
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

Vec A_vec(Vec v) { return {v[2], v[0] + 2 * v[2], v[1] - v[2]}; }
int gram(Vec x, Vec y) {
    return x[0] * (y[0] - y[1] + 2 * y[2])
         + x[1] * (-y[0] + 2 * y[1] - 3 * y[2])
         + x[2] * (2 * y[0] - 3 * y[1] + 6 * y[2]);
}
Vec w_wt[8];
int code(Vec r) { return r[0] + 4 * r[1] + 16 * r[2]; }

struct ModContext {
    int P;
    Series th[8];
    int mulp(int a, int b) const { return int((ll(a) * b) % P); }
    int powp(int x, ll n) const {
        n %= (P - 1); if (n < 0) n += P - 1;
        int a = 1;
        while (n) { if (n & 1) a = mulp(a, x); x = mulp(x, x); n >>= 1; }
        return a;
    }
    int invp(int x) const { return powp(x, P - 2); }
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
    int mulp(int a, int b) const { return int((ll(a) * b) % P); }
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
    vector<Row> extract_nullspace_dense() {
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
        vector<Row> out;
        for (int fc : free_cols) {
            Row v(cols, 0);
            v[fc] = 1;
            for (int j = 0; j < cols; ++j)
                if (!piv[j].empty() && piv[j][fc] != 0) v[j] = P - piv[j][fc];
            out.push_back(std::move(v));
        }
        return out;
    }
};

// Enumerator for a single block (or all blocks) at given degree & u47_cap
void extract_blocks(
    int P, int deg_tot, int u47_cap, int par, int n_runs, int single_blk,
    BlockEchelon blk_ech[64]
) {
    ModContext ctx{P};
    for (int b = 0; b < 64; ++b) blk_ech[b].reset(P);
    array<Row, S> blk_rows[64];
    Mon cur_mon{};
    bool record_mons = true;

    auto dfs = [&](auto& self, int d, int first, int u47_deg, Vec r, const Series& s) -> void {
        if (d == deg_tot) {
            if ((u47_deg & 1) != par) return;
            int b = code(r);
            if (single_blk != -1 && b != single_blk) return;
            if (record_mons) blk_ech[b].mons.push_back(cur_mon);
            int lim = (N - r[0]) / 4;
            for (int i = 0; i <= lim; ++i) blk_rows[b][i].push_back(s[i]);
            return;
        }
        int rem = deg_tot - d;
        for (int j = first; j < 8; ++j) {
            int nu47 = u47_deg + (j >= 4 ? 1 : 0);
            if (nu47 > u47_cap) continue;
            if (j >= 4 && u47_deg + rem > u47_cap) break;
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

    for (int it = 1; it <= n_runs; ++it) {
        ctx.specialize(it + 1, it * it + it + 11);
        Series one{}; one[0] = 1;
        dfs(dfs, 0, 0, 0, {0, 0, 0}, one);
        record_mons = false;
        for (int b = 0; b < 64; ++b) {
            if (single_blk != -1 && b != single_blk) continue;
            int lim = (N - (b % 4)) / 4;
            for (int k = 0; k <= lim; ++k) {
                if (!blk_rows[b][k].empty()) {
                    blk_ech[b].add(blk_rows[b][k]);
                    blk_rows[b][k].clear();
                }
            }
        }
    }
}

void dump_block_nullspace(const string& path, int P, BlockEchelon& be) {
    auto nsp = be.extract_nullspace_dense();
    ofstream out(path);
    out << P << " " << be.cols << " " << nsp.size() << "\n";
    for (int j = 0; j < be.cols; ++j) {
        for (int k = 0; k < 8; ++k) out << be.mons[j][k] << (k == 7 ? '\n' : ' ');
    }
    for (const auto& v : nsp) {
        for (int j = 0; j < be.cols; ++j) out << v[j] << (j + 1 == be.cols ? '\n' : ' ');
    }
}

int main() {
    auto t0 = chrono::steady_clock::now();
    for (int j = 0; j < 8; ++j) {
        Vec x{j & 1, (j >> 1) & 1, (j >> 2) & 1};
        w_wt[j] = {gram(x, x) & 3, gram(x, A_vec(x)) & 3, gram(x, A_vec(A_vec(x))) & 3};
    }

    // 1. Check exact per-block nullities of I_13 ODD cap<=7 mod 65537 AND check if u_4^7..u_7^7 are ZERO!
    BlockEchelon be13[64];
    extract_blocks(65537, 13, 7, 1, 20, -1, be13);
    cout << "=== 1. Per-block nullities of I_13 ODD cap<=7 (mod 65537) ===\n";
    int sample_blk = -1;
    int nz_pure7 = 0;
    for (int b = 0; b < 64; ++b) {
        if (be13[b].cols == 0) continue;
        int nul = be13[b].cols - be13[b].rk;
        cout << "  blk=" << b << " (" << (b%4) << ((b/4)%4) << (b/16) << "): cols=" << be13[b].cols
             << " rk=" << be13[b].rk << " nul=" << nul << "\n";
        if (sample_blk == -1 && nul > 0) sample_blk = b;
        auto nsp = be13[b].extract_nullspace_dense();
        for (const auto& v : nsp) {
            for (int j = 0; j < be13[b].cols; ++j) {
                if (!v[j]) continue;
                const auto& m = be13[b].mons[j];
                if (m[4] == 7 || m[5] == 7 || m[6] == 7 || m[7] == 7) ++nz_pure7;
            }
        }
    }
    cout << "  Pure-7 terms (u_4^7, u_5^7, u_6^7, u_7^7) across ALL 156 polys of I_13 ODD cap<=7: " << nz_pure7 << "\n";

    // 2. Dump sample_blk of I_13 ODD cap<=7 at 4 primes (65537, 65521, 65519, 65497) for CRT/rat-recon test!
    cout << "\n=== 2. Dumping block " << sample_blk << " of I_13 ODD cap<=7 at 4 primes ===\n";
    for (int pr : {65537, 65521, 65519, 65497}) {
        BlockEchelon tmp[64];
        extract_blocks(pr, 13, 7, 1, 20, sample_blk, tmp);
        string fn = "output/probe_i13_b" + to_string(sample_blk) + "_p" + to_string(pr) + ".txt";
        dump_block_nullspace(fn, pr, tmp[sample_blk]);
        cout << "  Wrote " << fn << " (cols=" << tmp[sample_blk].cols
             << ", nul=" << (tmp[sample_blk].cols - tmp[sample_blk].rk) << ")\n" << flush;
    }

    // 3. Also check which odd block of I_14 ODD cap<=7 contains u_0^7 * u_4^7 (weight = 7*w(u_4) mod 4 = 3*w(u_4) mod 4)!
    Vec w_u4_7 = {(3 * w_wt[4][0]) % 4, (3 * w_wt[4][1]) % 4, (3 * w_wt[4][2]) % 4};
    int blk_u47 = code(w_u4_7);
    cout << "\n=== 3. Checking I_14 ODD cap<=7 block " << blk_u47 << " (contains u_0^7 u_4^7!) at 4 primes ===\n";
    for (int pr : {65537, 65521, 65519, 65497}) {
        BlockEchelon tmp[64];
        extract_blocks(pr, 14, 7, 1, 28, blk_u47, tmp);
        string fn = "output/probe_i14_b" + to_string(blk_u47) + "_p" + to_string(pr) + ".txt";
        dump_block_nullspace(fn, pr, tmp[blk_u47]);
        cout << "  Wrote " << fn << " (cols=" << tmp[blk_u47].cols
             << ", nul=" << (tmp[blk_u47].cols - tmp[blk_u47].rk) << ")\n" << flush;
    }

    cout << "Done in " << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s\n";
    return 0;
}
