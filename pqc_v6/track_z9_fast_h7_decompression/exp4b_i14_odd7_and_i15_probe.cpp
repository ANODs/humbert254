// Track Z9 — Experiment 4b:
// 1. Check WHICH 4 monomials are un-pivoted in I_13 ODD cap<=7 (rk=132/200).
// 2. Extract ALL 32 ODD blocks of I_14 ODD cap<=7 (200 cols!) -> Does it hit EXACT rk=136/200
//    with non_piv = {1:4, 3:20, 5:40} (ZERO deg-7 non-pivots, ZERO Stage-1!)?!
// 3. Measure EXACT F_{p^2} multiplication count (Markowitz + 56-pivot selective back-sub!)
//    and verify Stickelberger commutation + EXACT eigenvector recovery of u_pt!
// 4. Probe 1 block of I_15 ODD cap<=5 and I_15 EVEN cap<=6 and I_16 ODD cap<=5!
//
// Compile & run:
//   g++ -O3 -std=c++17 exp4b_i14_odd7_and_i15_probe.cpp -o exp4b_i14_odd7_and_i15_probe && ./exp4b_i14_odd7_and_i15_probe
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;

constexpr int P = 65537;
constexpr int N = 240;
constexpr int S = N / 4 + 1;
constexpr int BOUND_ABC = 16; // 16^2 = 256 >= 240

using ll = int64_t;
using Series = array<int, S>;
using Vec = array<int, 3>;
using Row = vector<int>;
using Mon = array<int, 8>;
using Mon4 = array<int, 4>;

inline int addp(int a, int b) { int s = a + b; return s >= P ? s - P : s; }
inline int subp(int a, int b) { int s = a - b; return s < 0 ? s + P : s; }
inline int mulp(int a, int b) { return int((ll(a) * b) % P); }
int powp(int x, ll n) {
    n %= (P - 1);
    if (n < 0) n += P - 1;
    int a = 1;
    while (n) {
        if (n & 1) a = mulp(a, x);
        x = mulp(x, x);
        n >>= 1;
    }
    return a;
}
inline int invp(int x) { return powp(x, P - 2); }

struct Fp2 {
    int a, b;
    Fp2(int a_ = 0, int b_ = 0) : a((a_ % P + P) % P), b((b_ % P + P) % P) {}
    bool is_zero() const { return a == 0 && b == 0; }
    bool operator==(const Fp2& o) const { return a == o.a && b == o.b; }
    bool operator!=(const Fp2& o) const { return !(*this == o); }
    Fp2 operator+(const Fp2& o) const { return Fp2(addp(a, o.a), addp(b, o.b)); }
    Fp2 operator-(const Fp2& o) const { return Fp2(subp(a, o.a), subp(b, o.b)); }
    Fp2 operator-() const { return Fp2(a ? P - a : 0, b ? P - b : 0); }
    Fp2 operator*(const Fp2& o) const {
        return Fp2(int((ll(a) * o.a + 3LL * b * o.b) % P),
                   int((ll(a) * o.b + ll(b) * o.a) % P));
    }
    Fp2 mul_fp(int c) const { return Fp2(mulp(a, c), mulp(b, c)); }
    Fp2 inv() const {
        int denom = int(((ll(a) * a - 3LL * b * b) % P + P) % P);
        int id = invp(denom);
        return Fp2(mulp(a, id), mulp(b ? P - b : 0, id));
    }
};

int sqrt_fp(int x) {
    x %= P; if (x < 0) x += P;
    if (x == 0) return 0;
    if (powp(x, (P - 1) / 2) != 1) return -1;
    int m = 16, c = 3, t = x, r = x;
    while (t != 1) {
        int i = 1, tt = mulp(t, t);
        while (tt != 1) { tt = mulp(tt, tt); ++i; }
        int b = c;
        for (int k = 0; k < m - i - 1; ++k) b = mulp(b, b);
        m = i; c = mulp(b, b); t = mulp(t, c); r = mulp(r, b);
    }
    return min(r, P - r);
}

bool sqrt_fp2(Fp2 z, Fp2& out) {
    if (z.is_zero()) { out = Fp2(0, 0); return true; }
    if (z.b == 0) {
        int r = sqrt_fp(z.a);
        if (r >= 0) { out = Fp2(r, 0); return true; }
        int r3 = sqrt_fp(mulp(z.a, invp(3)));
        if (r3 >= 0) { out = Fp2(0, r3); return true; }
        return false;
    }
    int norm = int(((ll(z.a) * z.a - 3LL * z.b * z.b) % P + P) % P);
    int d = sqrt_fp(norm);
    if (d < 0) return false;
    int inv2 = (P + 1) / 2;
    int x = sqrt_fp(mulp(addp(z.a, d), inv2));
    if (x < 0) x = sqrt_fp(mulp(subp(z.a, d), inv2));
    if (x < 0) return false;
    int y = mulp(z.b, invp(addp(x, x)));
    out = Fp2(x, y);
    return true;
}

const int ALPHA[8] = {0, 2, 4, 6, 5, 7, 1, 3};
const int GAL[8]   = {0, 3, 4, 7, 6, 5, 2, 1};
const int PIG[8]   = {0, 3, 5, 6, 2, 1, 7, 4};
const int PHASE_TABLE[8][8] = {
    {0, 0, 0, 0, 0, 0, 0, 0},
    {0, 1, 2, 1, 2, 3, 2, 1},
    {0, 3, 1, 0, 2, 3, 3, 0},
    {0, 0, 3, 1, 0, 2, 1, 1},
    {0, 2, 2, 2, 3, 1, 1, 1},
    {0, 3, 0, 3, 1, 0, 3, 2},
    {0, 1, 3, 2, 1, 0, 0, 1},
    {0, 2, 1, 3, 3, 3, 2, 2},
};

struct Term8 { Mon m; int c; };
vector<Term8> P0_poly, P1_poly, P2_poly;
int PHASES[4];

Mon perm_mon(const Mon& e, const int p[8]) {
    Mon z{};
    for (int j = 0; j < 8; ++j) z[p[j]] = e[j];
    return z;
}

void init_p012() {
    int i_val = powp(3, (P - 1) / 4);
    PHASES[0] = 1; PHASES[1] = i_val; PHASES[2] = P - 1; PHASES[3] = P - i_val;
    vector<pair<int, Mon>> seeds = {
        {1, {2, 4, 0, 0, 0, 4, 0, 0}},
        {2, {3, 3, 0, 0, 1, 1, 2, 0}},
        {2, {2, 3, 0, 1, 2, 1, 0, 1}},
        {-2, {1, 5, 0, 0, 1, 1, 0, 2}},
        {-2, {1, 4, 1, 0, 1, 2, 1, 0}},
        {2, {1, 3, 2, 0, 3, 1, 0, 0}},
        {6, {0, 3, 0, 1, 1, 2, 1, 2}},
    };
    map<Mon, int> m0;
    for (auto& [c, e] : seeds) {
        Mon cur = e;
        for (int k = 0; k < 7; ++k) {
            m0[cur] += c;
            cur = perm_mon(cur, ALPHA);
        }
    }
    for (auto& [e, c] : m0) {
        if (!c) continue;
        int cm = (c % P + P) % P;
        P0_poly.push_back({e, cm});
        Mon e1 = perm_mon(e, GAL);
        P1_poly.push_back({e1, cm});
        P2_poly.push_back({perm_mon(e1, GAL), cm});
    }
}

array<Fp2, 8> wht8_fp2(array<Fp2, 8> a) {
    for (int s : {1, 2, 4})
        for (int i = 0; i < 8; i += 2 * s)
            for (int j = i; j < i + s; ++j) {
                Fp2 u = a[j], w = a[j + s];
                a[j] = u + w; a[j + s] = u - w;
            }
    return a;
}

array<Fp2, 3> eval_p012(const array<Fp2, 8>& u) {
    Fp2 pws[8][6];
    for (int k = 0; k < 8; ++k) {
        pws[k][0] = Fp2(1, 0);
        for (int e = 1; e < 6; ++e) pws[k][e] = pws[k][e - 1] * u[k];
    }
    array<Fp2, 3> out{};
    const vector<Term8>* polys[3] = {&P0_poly, &P1_poly, &P2_poly};
    for (int t = 0; t < 3; ++t) {
        Fp2 acc(0, 0);
        for (const auto& tm : *polys[t]) {
            Fp2 pr(1, 0);
            for (int k = 0; k < 8; ++k) if (tm.m[k]) pr = pr * pws[k][tm.m[k]];
            acc = acc + pr.mul_fp(tm.c);
        }
        out[t] = acc;
    }
    return out;
}

bool check_full10(const array<Fp2, 8>& u) {
    auto v = eval_p012(u);
    if (!(v[0] == v[1] && v[1] == v[2])) return false;
    for (int b : {0, 1, 2, 4}) {
        array<Fp2, 8> tu;
        for (int a = 0; a < 8; ++a) tu[a] = u[a].mul_fp(PHASES[PHASE_TABLE[b][a]]);
        auto ht = wht8_fp2(tu);
        array<Fp2, 8> st;
        for (int k = 0; k < 8; ++k) st[k] = ht[PIG[k]];
        auto w = eval_p012(st);
        if (!(w[0] == w[1] && w[1] == w[2])) return false;
    }
    return true;
}

bool step_h7(const array<Fp2, 8>& u, int b, array<Fp2, 8>& out) {
    array<Fp2, 8> tu;
    for (int a = 0; a < 8; ++a) tu[a] = u[a].mul_fp(PHASES[PHASE_TABLE[b][a]]);
    auto hu = wht8_fp2(tu);
    for (int a = 0; a < 8; ++a) hu[a] = hu[a] * hu[a];
    auto u2 = wht8_fp2(hu);
    if (u2[0].is_zero()) return false;
    Fp2 inv0 = u2[0].inv();
    array<Fp2, 8> r; r[0] = Fp2(1, 0);
    for (int a = 1; a < 8; ++a) if (!sqrt_fp2(u2[a] * inv0, r[a])) return false;
    int found = 0;
    array<Fp2, 8> best{};
    for (int s = 0; s < 16; ++s) {
        auto c = r;
        if (s & 1) c[3] = -c[3]; if (s & 2) c[5] = -c[5];
        if (s & 4) c[6] = -c[6]; if (s & 8) c[7] = -c[7];
        auto v = eval_p012(c);
        if (v[0] == v[1] && v[1] == v[2] && check_full10(c)) { best = c; ++found; }
    }
    if (found >= 1) { out = best; return true; }
    return false;
}

array<Fp2, 8> find_smooth_point_fp2(uint32_t seed) {
    mt19937 rng(seed);
    for (int outer = 0; outer < 20000; ++outer) {
        Fp2 t(int(rng() % (P - 2)) + 1, int(rng() % (P - 2)) + 1);
        Fp2 t2 = t * t, t3 = t2 * t;
        array<Fp2, 8> u = {Fp2(1, 0), t, t2, t, t2, t3, t2, t};
        array<Fp2, 8> u1, u2, u3;
        bool ok1 = false;
        for (int b = 2; b < 8; ++b) { if (step_h7(u, b, u1)) { ok1 = true; break; } }
        if (!ok1) continue;
        for (int b = 0; b < 8; ++b) {
            if (step_h7(u1, b, u2)) {
                for (int b3 = 0; b3 < 8; ++b3) {
                    if (step_h7(u2, b3, u3)) {
                        bool all_diff = true;
                        for (int i = 0; i < 8; ++i)
                            for (int j = i + 1; j < 8; ++j)
                                if (u3[i] == u3[j] || u3[i] == -u3[j]) all_diff = false;
                        if (all_diff) {
                            Fp2 inv0 = u3[0].inv();
                            for (int a = 0; a < 8; ++a) u3[a] = u3[a] * inv0;
                            assert(check_full10(u3));
                            return u3;
                        }
                    }
                }
            }
        }
    }
    throw runtime_error("Failed to find smooth point");
}

Vec A_vec(Vec v) { return {v[2], v[0] + 2 * v[2], v[1] - v[2]}; }
int gram(Vec x, Vec y) {
    return x[0] * (y[0] - y[1] + 2 * y[2])
         + x[1] * (-y[0] + 2 * y[1] - 3 * y[2])
         + x[2] * (2 * y[0] - 3 * y[1] + 6 * y[2]);
}
Vec w_wt[8];
Series th[8];
int code(Vec r) { return r[0] + 4 * r[1] + 16 * r[2]; }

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

struct BlockEchelon {
    int cols = 0, rk = 0;
    vector<Mon> mons;
    vector<Row> piv;
    void reset() { cols = 0; rk = 0; mons.clear(); piv.clear(); }
    void add(Row& row) {
        if (!cols) { cols = int(row.size()); piv.resize(cols); }
        if (rk == cols) return;
        for (int j = 0; j < cols; ++j) {
            int f = row[j];
            if (!f) continue;
            if (piv[j].empty()) {
                int inv = invp(f);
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
    vector<vector<pair<int, int>>> extract_nullspace_idx() {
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
        vector<vector<pair<int, int>>> out;
        for (int fc : free_cols) {
            vector<pair<int, int>> poly;
            poly.push_back({fc, 1});
            for (int j = 0; j < cols; ++j)
                if (!piv[j].empty() && piv[j][fc] != 0) poly.push_back({j, P - piv[j][fc]});
            out.push_back(std::move(poly));
        }
        return out;
    }
};

int D_CUR = 14, U47_CAP = 7, TARGET_PAR = 1, TARGET_BLK = -1;
BlockEchelon blk_ech[64];
array<Row, S> blk_rows[64];
Mon cur_mon{};
bool record_mons = true;

void enumerate_pruned(int d, int first, int u47_deg, Vec r, const Series& s) {
    if (d == D_CUR) {
        if (TARGET_PAR != -1 && (u47_deg & 1) != TARGET_PAR) return;
        int b = code(r);
        if (TARGET_BLK != -1 && b != TARGET_BLK) return;
        if (record_mons) blk_ech[b].mons.push_back(cur_mon);
        int lim = (N - r[0]) / 4;
        for (int i = 0; i <= lim; ++i) blk_rows[b][i].push_back(s[i]);
        return;
    }
    int rem = D_CUR - d;
    for (int j = first; j < 8; ++j) {
        int nu47 = u47_deg + (j >= 4 ? 1 : 0);
        if (nu47 > U47_CAP) continue;
        if (j >= 4 && u47_deg + rem > U47_CAP) break;
        Vec t;
        for (int u = 0; u < 3; ++u) t[u] = (r[u] + w_wt[j][u]) % 4;
        int carry = (r[0] + w_wt[j][0]) / 4;
        int lim = (N - t[0]) / 4;
        Series out{};
        for (int k = carry; k <= lim; ++k) {
            ll v = 0;
            for (int h = 0; h <= k - carry; ++h) v += ll(s[h]) * th[j][k - carry - h];
            out[k] = int(v % P);
        }
        cur_mon[j]++;
        enumerate_pruned(d + 1, j, nu47, t, out);
        cur_mon[j]--;
    }
}

vector<Mon4> shifts_of_deg4(int d) {
    vector<Mon4> out;
    for (int a = 0; a <= d; ++a)
        for (int b = 0; b <= d - a; ++b)
            for (int c = 0; c <= d - a - b; ++c)
                out.push_back({a, b, c, d - a - b - c});
    return out;
}

vector<vector<pair<int, Fp2>>> extract_eval_rows(
    const string& label, int deg_tot, int u47_cap, int par, int n_runs,
    const array<Fp2, 8>& u_pt, const map<Mon4, int>& c2i, int single_blk = -1
) {
    auto t0 = chrono::steady_clock::now();
    D_CUR = deg_tot; U47_CAP = u47_cap; TARGET_PAR = par; TARGET_BLK = single_blk;
    for (int b = 0; b < 64; ++b) {
        blk_ech[b].reset();
        for (int k = 0; k < S; ++k) blk_rows[b][k].clear();
    }
    record_mons = true;
    int prev_nul = -1;
    for (int it = 1; it <= n_runs; ++it) {
        specialize(it + 1, it * it + it + 11);
        Series one{}; one[0] = 1;
        enumerate_pruned(0, 0, 0, {0, 0, 0}, one);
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
        if (it % 6 == 0 || it == n_runs) {
            int tc = 0, tr = 0;
            for (int b = 0; b < 64; ++b) { tc += blk_ech[b].cols; tr += blk_ech[b].rk; }
            int nul = tc - tr;
            cout << "    [" << label << "] run " << it << ": cols=" << tc << " rk=" << tr << " nul=" << nul << "\n" << flush;
            if (it >= 24 && nul == prev_nul) break;
            prev_nul = nul;
        }
    }
    int tc = 0, tr = 0;
    for (int b = 0; b < 64; ++b) { tc += blk_ech[b].cols; tr += blk_ech[b].rk; }
    cout << "  => [" << label << "] " << chrono::duration<double>(chrono::steady_clock::now() - t0).count()
         << "s: cols=" << tc << " rk=" << tr << " nul=" << (tc - tr) << "\n" << flush;
    if (single_blk != -1 || tc == tr) return {};

    Fp2 pws_u[8][18];
    for (int k = 0; k < 8; ++k) {
        pws_u[k][0] = Fp2(1, 0);
        for (int e = 1; e <= deg_tot; ++e) pws_u[k][e] = pws_u[k][e - 1] * u_pt[k];
    }
    vector<vector<pair<int, Fp2>>> rows;
    int nz_van = 0, tot = 0;
    for (int b = 0; b < 64; ++b) {
        if (blk_ech[b].cols == 0 || blk_ech[b].rk == blk_ech[b].cols) continue;
        auto nsp = blk_ech[b].extract_nullspace_idx();
        const auto& mons_b = blk_ech[b].mons;
        for (const auto& poly : nsp) {
            ++tot;
            Fp2 acc(0, 0);
            map<int, Fp2> row_acc;
            for (const auto& [j, cf] : poly) {
                const Mon& m = mons_b[j];
                Fp2 v03 = (pws_u[0][m[0]] * pws_u[1][m[1]]) * (pws_u[2][m[2]] * pws_u[3][m[3]]);
                Fp2 v47 = (pws_u[4][m[4]] * pws_u[5][m[5]]) * (pws_u[6][m[6]] * pws_u[7][m[7]]);
                acc = acc + (v03 * v47).mul_fp(cf);
                int ci = c2i.at({m[4], m[5], m[6], m[7]});
                row_acc[ci] = row_acc[ci] + v03.mul_fp(cf);
            }
            if (!acc.is_zero()) ++nz_van;
            vector<pair<int, Fp2>> sp;
            for (auto& [ci, val] : row_acc) if (!val.is_zero()) sp.push_back({ci, val});
            if (!sp.empty()) rows.push_back(std::move(sp));
        }
    }
    cout << "    Vanishing check on u_pt: " << nz_van << "/" << tot << " nonzero!\n" << flush;
    assert(nz_van == 0);
    return rows;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    init_p012();
    auto u_pt = find_smooth_point_fp2(20261213);
    for (int j = 0; j < 8; ++j) {
        Vec x{j & 1, (j >> 1) & 1, (j >> 2) & 1};
        w_wt[j] = {gram(x, x) & 3, gram(x, A_vec(x)) & 3, gram(x, A_vec(A_vec(x))) & 3};
    }

    vector<Mon4> cols7;
    map<Mon4, int> c2i7;
    for (int dg = 7; dg >= 1; dg -= 2)
        for (auto m : shifts_of_deg4(dg)) { c2i7[m] = int(cols7.size()); cols7.push_back(m); }
    int n_cols = int(cols7.size()); // 200

    cout << "=== 1. I_13 ODD cap<=7 (ALL 32 ODD BLOCKS) ===\n";
    auto rows13 = extract_eval_rows("I_13 ODD cap<=7", 13, 7, 1, 24, u_pt, c2i7);

    // Check which 4 deg-7 monomials are un-pivoted in I_13!
    {
        vector<vector<pair<int, Fp2>>> pivs(n_cols);
        vector<bool> has_piv(n_cols, false);
        vector<Fp2> dense(n_cols);
        int rk = 0;
        for (const auto& r : rows13) {
            for (auto& [c, v] : r) dense[c] = v;
            for (int c = r[0].first; c < n_cols; ++c) {
                if (dense[c].is_zero()) continue;
                if (has_piv[c]) {
                    Fp2 fac = dense[c]; dense[c] = Fp2(0, 0);
                    for (auto& [jc, bv] : pivs[c]) dense[jc] = dense[jc] - fac * bv;
                } else {
                    Fp2 iv = dense[c].inv(); dense[c] = Fp2(0, 0);
                    for (int j = c + 1; j < n_cols; ++j)
                        if (!dense[j].is_zero()) { pivs[c].push_back({j, dense[j] * iv}); dense[j] = Fp2(0, 0); }
                    has_piv[c] = true; ++rk; break;
                }
            }
            fill(dense.begin(), dense.end(), Fp2(0, 0));
        }
        cout << "  I_13 ODD cap<=7 rk=" << rk << "/200. Un-pivoted deg-7 monomials:\n   ";
        for (int c = 0; c < n_cols; ++c) {
            auto m = cols7[c];
            if (!has_piv[c] && m[0] + m[1] + m[2] + m[3] == 7)
                cout << " (" << m[0] << "," << m[1] << "," << m[2] << "," << m[3] << ")";
        }
        cout << "\n";
    }

    cout << "\n=== 2. I_14 ODD cap<=7 (ALL 32 ODD BLOCKS, 200 COLS!) ===\n";
    auto rows14 = extract_eval_rows("I_14 ODD cap<=7", 14, 7, 1, 30, u_pt, c2i7);

    // Test Avenue A rank & Stickelberger closure on rows14 (and rows13 + rows14)!
    auto all_rows = rows13;
    all_rows.insert(all_rows.end(), rows14.begin(), rows14.end());

    // Prefer sparser rows (e.g., rows13 first!)
    vector<int> ord(all_rows.size());
    for (size_t i = 0; i < all_rows.size(); ++i) ord[i] = int(i);
    sort(ord.begin(), ord.end(), [&](int i, int j) {
        if (all_rows[i].size() != all_rows[j].size()) return all_rows[i].size() < all_rows[j].size();
        return i < j;
    });

    vector<vector<pair<int, Fp2>>> pivs(n_cols);
    vector<bool> has_piv(n_cols, false);
    vector<int> sel_rows;
    vector<Fp2> dense(n_cols);
    int rk = 0;
    for (int ri : ord) {
        for (auto& [c, v] : all_rows[ri]) dense[c] = v;
        for (int c = all_rows[ri][0].first; c < n_cols; ++c) {
            if (dense[c].is_zero()) continue;
            if (has_piv[c]) {
                Fp2 fac = dense[c]; dense[c] = Fp2(0, 0);
                for (auto& [jc, bv] : pivs[c]) dense[jc] = dense[jc] - fac * bv;
            } else {
                Fp2 iv = dense[c].inv(); dense[c] = Fp2(0, 0);
                for (int j = c + 1; j < n_cols; ++j)
                    if (!dense[j].is_zero()) { pivs[c].push_back({j, dense[j] * iv}); dense[j] = Fp2(0, 0); }
                has_piv[c] = true; sel_rows.push_back(ri); ++rk; break;
            }
        }
        fill(dense.begin(), dense.end(), Fp2(0, 0));
    }
    map<int, int> np_deg;
    vector<int> B_cols;
    for (int c = 0; c < n_cols; ++c) {
        if (!has_piv[c]) {
            auto m = cols7[c];
            np_deg[m[0] + m[1] + m[2] + m[3]]++;
            B_cols.push_back(c);
        }
    }
    cout << "  >>> I_13 + I_14 ODD cap<=7: rk=" << rk << "/200 | non_piv={";
    bool first = true;
    for (auto& [dg, cnt] : np_deg) { if (!first) cout << ", "; cout << dg << ":" << cnt; first = false; }
    cout << "} <<<\n";
    int n_from_13 = 0, n_from_14 = 0;
    double avg_nnz = 0;
    for (int ri : sel_rows) {
        if (ri < int(rows13.size())) ++n_from_13; else ++n_from_14;
        avg_nnz += all_rows[ri].size();
    }
    cout << "  Selected rows: " << n_from_13 << " from I_13 + " << n_from_14 << " from I_14 (avg_nnz=" << avg_nnz / rk << ")\n";

    // If rk == 136 (B_64^odd completely closed!), run Two-Stage Markowitz (80 unneeded deg-7 first,
    // then 56 needed cols, selective 56-pivot back-sub!) AND verify Stickelberger + exact eigenvector!
    if (rk == 136 && B_cols.size() == 64 && np_deg.count(7) == 0) {
        set<int> B_set(B_cols.begin(), B_cols.end());
        set<int> needed_pivs;
        for (int c : B_cols) {
            Mon4 m = cols7[c];
            int tc = c2i7.at({m[0] + 2, m[1], m[2], m[3]});
            if (!B_set.count(tc)) needed_pivs.insert(tc);
        }
        cout << "  Needed pivots for M_{u_4^2} ONLY: " << needed_pivs.size() << " (out of 136!)\n";

        // Two-stage Markowitz: Stage A = unneeded pivots (136 - needed), Stage B = needed pivots!
        vector<unordered_map<int, Fp2>> active(rk);
        vector<unordered_set<int>> col_rows(n_cols);
        for (int i = 0; i < rk; ++i)
            for (auto& [c, v] : all_rows[sel_rows[i]]) { active[i][c] = v; col_rows[c].insert(i); }

        auto run_stage = [&](const vector<bool>& allowed, vector<pair<int, vector<pair<int, Fp2>>>>& out_pivs) -> ll {
            ll muls = 0;
            while (true) {
                ll best_sc = (1LL << 60); int best_r = -1, best_c = -1;
                for (int c = 0; c < n_cols; ++c) {
                    if (!allowed[c] || col_rows[c].empty()) continue;
                    ll cd = ll(col_rows[c].size());
                    if (cd - 1 > best_sc) continue;
                    int min_r = -1; size_t min_len = (1ULL << 60);
                    for (int ri : col_rows[c])
                        if (active[ri].size() < min_len) { min_len = active[ri].size(); min_r = ri; }
                    ll sc = (cd - 1) * ll(min_len - 1);
                    if (sc < best_sc) { best_sc = sc; best_r = min_r; best_c = c; if (sc == 0) break; }
                }
                if (best_r == -1) break;
                int pr = best_r, pc = best_c;
                Fp2 iv = active[pr][pc].inv();
                active[pr].erase(pc); col_rows[pc].erase(pr);
                vector<pair<int, Fp2>> pnorm; pnorm.reserve(active[pr].size());
                for (auto& [jc, v] : active[pr]) { col_rows[jc].erase(pr); pnorm.push_back({jc, v * iv}); }
                muls += ll(pnorm.size());
                active[pr].clear();
                out_pivs.push_back({pc, pnorm});
                vector<int> targets(col_rows[pc].begin(), col_rows[pc].end());
                col_rows[pc].clear();
                for (int tr : targets) {
                    Fp2 fac = active[tr][pc]; active[tr].erase(pc);
                    for (const auto& [jc, bv] : pnorm) {
                        Fp2 prod = fac * bv; ++muls;
                        auto it = active[tr].find(jc);
                        if (it == active[tr].end()) { active[tr][jc] = -prod; col_rows[jc].insert(tr); }
                        else {
                            Fp2 nv = it->second - prod;
                            if (nv.is_zero()) { active[tr].erase(it); col_rows[jc].erase(tr); }
                            else it->second = nv;
                        }
                    }
                }
            }
            return muls;
        };

        vector<bool> stageA(n_cols, false), stageB(n_cols, false);
        for (int c = 0; c < n_cols; ++c) {
            if (B_set.count(c)) continue;
            if (needed_pivs.count(c)) stageB[c] = true; else stageA[c] = true;
        }
        vector<pair<int, vector<pair<int, Fp2>>>> pivA, pivB;
        ll mA = run_stage(stageA, pivA);
        ll mB = run_stage(stageB, pivB);

        // Back-substitute ONLY pivB (56 pivots!) into B_64!
        map<int, int> b2idx;
        for (int i = 0; i < 64; ++i) b2idx[B_cols[i]] = i;
        unordered_map<int, vector<Fp2>> nf;
        for (int c : B_cols) { vector<Fp2> v(64, Fp2(0, 0)); v[b2idx[c]] = Fp2(1, 0); nf[c] = std::move(v); }
        ll mBS = 0;
        for (int idx = int(pivB.size()) - 1; idx >= 0; --idx) {
            int pc = pivB[idx].first;
            vector<Fp2> v(64, Fp2(0, 0));
            for (const auto& [jc, pv] : pivB[idx].second) {
                const auto& nj = nf.at(jc);
                for (int k = 0; k < 64; ++k) if (!nj[k].is_zero()) { v[k] = v[k] - pv * nj[k]; ++mBS; }
            }
            nf[pc] = std::move(v);
        }
        // Build Mx and check EXACT left eigenvector of u_pt!
        vector<vector<Fp2>> Mx(64, vector<Fp2>(64, Fp2(0, 0)));
        for (int j = 0; j < 64; ++j) {
            Mon4 m = cols7[B_cols[j]];
            const auto& vec = nf.at(c2i7.at({m[0] + 2, m[1], m[2], m[3]}));
            for (int i = 0; i < 64; ++i) Mx[i][j] = vec[i];
        }
        Fp2 pws4[4][8];
        for (int k = 0; k < 4; ++k) { pws4[k][0] = Fp2(1, 0); for (int e = 1; e < 8; ++e) pws4[k][e] = pws4[k][e - 1] * u_pt[4 + k]; }
        vector<Fp2> v_true(64);
        for (int i = 0; i < 64; ++i) {
            Mon4 m = cols7[B_cols[i]];
            v_true[i] = (pws4[0][m[0]] * pws4[1][m[1]]) * (pws4[2][m[2]] * pws4[3][m[3]]);
        }
        Fp2 lam = u_pt[4] * u_pt[4];
        bool eig_ok = true;
        for (int j = 0; j < 64; ++j) {
            Fp2 lhs(0, 0);
            for (int i = 0; i < 64; ++i) lhs = lhs + v_true[i] * Mx[i][j];
            if (lhs != lam * v_true[j]) { eig_ok = false; break; }
        }
        cout << "  >>> EXACT ODD cap<=7 (136 x 200, ZERO Stage-1!!):\n"
             << "      StageA(" << pivA.size() << " unneeded)=" << mA
             << " + StageB(" << pivB.size() << " needed)=" << mB
             << " + Backsub(" << pivB.size() << "->64)=" << mBS
             << " = TOTAL " << (mA + mB + mBS) << " F_{p^2} muls (+ 136 invs) | eig_u="
             << (eig_ok ? "EXACT!!" : "FAIL") << " <<<\n";
    }

    // 3. Probe I_15 ODD cap<=5 and I_15 EVEN cap<=6 (1 block each -> ~1s!)
    cout << "\n=== 3. Single-Block Probes for I_15 (ODD cap<=5, EVEN cap<=6) ===\n";
    int odd_blk = code(w_wt[4]);
    extract_eval_rows("I_15 ODD  cap<=5 (1 blk)", 15, 5, 1, 24, u_pt, c2i7, odd_blk);
    extract_eval_rows("I_15 EVEN cap<=6 (blk 0)", 15, 6, 0, 24, u_pt, c2i7, 0);
    extract_eval_rows("I_16 ODD  cap<=5 (1 blk)", 16, 5, 1, 24, u_pt, c2i7, odd_blk);

    cout << "\nTotal elapsed: " << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s\n";
    return 0;
}
