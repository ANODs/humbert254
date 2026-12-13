// Track Z9 — Experiment 3:
// 1. Exact Stickelberger closure & bit-exact point recovery for ODD cap=9 (340 x 420, pure I_12 direct!).
// 2. Exact Two-Stage Markowitz F_{p^2} multiplication counts for:
//    (a) ODD  cap=9  (pure I_12 direct: 340 rows x 420 cols)
//    (b) ODD  cap=9  with SPARSE basis selection inside each weight block!
//    (c) EVEN cap=8  (pure I_12 direct: 224 rows x 295 cols) — check if 7 missing deg-8 cols block M_{u4^2}
//                    AND test minimal deg-10 supplement to get the 7 missing deg-8 eqs!
//    (d) EVEN cap=10 (I_12 + shifts: 513 rows x 581 cols)
//    (e) Check W_10-only ODD cap=11 (656 rows x 784 cols) as pure-I_10 reference!
//
// Compile & run:
//   g++ -O3 -std=c++17 exp3_markowitz_i12_bench.cpp -o exp3_markowitz_i12_bench && ./exp3_markowitz_i12_bench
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
constexpr int D_TARGET = 12;
constexpr int N = 216;
constexpr int S = N / 4 + 1;
constexpr int RUNS = 18;
constexpr int BOUND_ABC = 15;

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

// =========================================================================
// Full I_12 extraction
// =========================================================================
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

BlockEchelon blk_ech[64];
array<Row, S> blk_rows[64];
Mon cur_mon{};
bool record_mons = true;

void enumerate_d12(int d, int first, Vec r, const Series& s) {
    if (d == D_TARGET) {
        int b = code(r);
        if (record_mons) blk_ech[b].mons.push_back(cur_mon);
        int lim = (N - r[0]) / 4;
        for (int i = 0; i <= lim; ++i) blk_rows[b][i].push_back(s[i]);
        return;
    }
    for (int j = first; j < 8; ++j) {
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
        enumerate_d12(d + 1, j, t, out);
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

// =========================================================================
// Two-Stage Markowitz exact F_{p^2} multiplication counter + Stickelberger verifier!
// =========================================================================
struct MarkowitzStats {
    int n_rows, n_cols, stage1_pivs, stage2_pivs, dim_B;
    ll stage1_muls, stage2_muls, backsub_muls, total_muls;
    int total_invs;
    double avg_nnz;
    bool commutes, recovered;
};

MarkowitzStats run_two_stage_markowitz(
    const string& label,
    const vector<vector<pair<int, Fp2>>>& all_rows, // rows with col indices in [0..n_cols)
    const vector<Mon4>& cols,
    int hi_deg_thresh, // columns with deg >= hi_deg_thresh are Stage 1; deg < hi_deg_thresh are Stage 2
    const array<Fp2, 8>& u_pt,
    bool verify_stickelberger
) {
    int n_cols = int(cols.size());
    map<Mon4, int> c2i;
    for (int i = 0; i < n_cols; ++i) c2i[cols[i]] = i;

    // Step 1: Select a full-rank independent subset of rows (preferring sparse rows and low min-deg!)
    // Actually: order rows by (max_deg_col ascending, nnz ascending) so we prefer rows that
    // ALREADY have zero hi-degree entries or smallest support!
    vector<int> r_ord(all_rows.size());
    for (size_t i = 0; i < all_rows.size(); ++i) r_ord[i] = int(i);
    sort(r_ord.begin(), r_ord.end(), [&](int i, int j) {
        int ci = all_rows[i][0].first, cj = all_rows[j][0].first;
        // Larger col index = LOWER degree! Prefer higher ci (= lower max degree!) and smaller nnz!
        if (ci != cj) return ci > cj;
        return all_rows[i].size() < all_rows[j].size();
    });

    vector<vector<pair<int, Fp2>>> ref_pivs(n_cols);
    vector<bool> has_piv(n_cols, false);
    vector<int> sel_rows;
    vector<Fp2> dense(n_cols);
    vector<int> nz_idx;
    for (int ri : r_ord) {
        for (auto& [c, v] : all_rows[ri]) { dense[c] = v; nz_idx.push_back(c); }
        int c = all_rows[ri][0].first;
        while (c < n_cols) {
            if (dense[c].is_zero()) { ++c; continue; }
            if (has_piv[c]) {
                Fp2 fac = dense[c];
                dense[c] = Fp2(0, 0);
                for (const auto& [jc, bv] : ref_pivs[c]) {
                    if (dense[jc].is_zero()) nz_idx.push_back(jc);
                    dense[jc] = dense[jc] - fac * bv;
                }
                ++c;
            } else {
                Fp2 iv = dense[c].inv();
                dense[c] = Fp2(0, 0);
                vector<pair<int, Fp2>> pnorm;
                for (int j = c + 1; j < n_cols; ++j) {
                    if (!dense[j].is_zero()) {
                        pnorm.push_back({j, dense[j] * iv});
                        dense[j] = Fp2(0, 0);
                    }
                }
                ref_pivs[c] = std::move(pnorm);
                has_piv[c] = true;
                sel_rows.push_back(ri);
                break;
            }
        }
        for (int idx : nz_idx) dense[idx] = Fp2(0, 0);
        nz_idx.clear();
    }

    vector<bool> is_hi(n_cols, false), is_B(n_cols, false);
    vector<int> B_cols;
    for (int c = 0; c < n_cols; ++c) {
        int dg = cols[c][0] + cols[c][1] + cols[c][2] + cols[c][3];
        if (dg >= hi_deg_thresh) is_hi[c] = true;
        else if (!has_piv[c]) { is_B[c] = true; B_cols.push_back(c); }
    }
    int rk = int(sel_rows.size());
    double sum_nnz = 0;
    for (int ri : sel_rows) sum_nnz += all_rows[ri].size();
    double avg_nnz = rk ? sum_nnz / rk : 0;

    // Step 2: Two-Stage Markowitz elimination on sel_rows!
    vector<unordered_map<int, Fp2>> active(rk);
    vector<bool> row_alive(rk, true);
    vector<unordered_set<int>> col_rows(n_cols);
    for (int i = 0; i < rk; ++i) {
        for (auto& [c, v] : all_rows[sel_rows[i]]) {
            active[i][c] = v;
            col_rows[c].insert(i);
        }
    }

    auto run_stage = [&](const vector<bool>& allowed_col, vector<pair<int, vector<pair<int, Fp2>>>>& out_pivs) -> ll {
        ll muls = 0;
        while (true) {
            ll best_sc = (1LL << 60);
            int best_r = -1, best_c = -1;
            for (int c = 0; c < n_cols; ++c) {
                if (!allowed_col[c] || col_rows[c].empty()) continue;
                ll cd = ll(col_rows[c].size());
                if (cd - 1 > best_sc) continue;
                int min_r = -1;
                size_t min_len = (1ULL << 60);
                for (int ri : col_rows[c]) {
                    if (active[ri].size() < min_len) { min_len = active[ri].size(); min_r = ri; }
                }
                ll sc = (cd - 1) * ll(min_len - 1);
                if (sc < best_sc) {
                    best_sc = sc; best_r = min_r; best_c = c;
                    if (sc == 0) break;
                }
            }
            if (best_r == -1) break;
            int pr = best_r, pc = best_c;
            row_alive[pr] = false;
            Fp2 pval = active[pr][pc];
            active[pr].erase(pc);
            col_rows[pc].erase(pr);
            Fp2 iv = pval.inv();
            vector<pair<int, Fp2>> pnorm;
            pnorm.reserve(active[pr].size());
            for (auto& [jc, v] : active[pr]) {
                col_rows[jc].erase(pr);
                pnorm.push_back({jc, v * iv});
            }
            muls += ll(pnorm.size());
            active[pr].clear();
            out_pivs.push_back({pc, pnorm});

            vector<int> targets(col_rows[pc].begin(), col_rows[pc].end());
            col_rows[pc].clear();
            for (int tr : targets) {
                Fp2 fac = active[tr][pc];
                active[tr].erase(pc);
                for (const auto& [jc, bv] : pnorm) {
                    Fp2 prod = fac * bv;
                    ++muls;
                    auto it = active[tr].find(jc);
                    if (it == active[tr].end()) {
                        active[tr][jc] = -prod;
                        col_rows[jc].insert(tr);
                    } else {
                        Fp2 nv = it->second - prod;
                        if (nv.is_zero()) {
                            active[tr].erase(it);
                            col_rows[jc].erase(tr);
                        } else {
                            it->second = nv;
                        }
                    }
                }
            }
        }
        return muls;
    };

    vector<pair<int, vector<pair<int, Fp2>>>> hi_pivs, lo_pivs;
    ll s1_muls = run_stage(is_hi, hi_pivs);

    // Check zero hi-leakage in remaining alive rows!
    int rem_hi_leak = 0;
    for (int i = 0; i < rk; ++i) {
        if (!row_alive[i]) continue;
        for (auto& [c, _] : active[i]) if (is_hi[c]) { ++rem_hi_leak; break; }
    }
    assert(rem_hi_leak == 0);

    vector<bool> lo_allowed(n_cols, false);
    for (int c = 0; c < n_cols; ++c) if (!is_hi[c] && !is_B[c]) lo_allowed[c] = true;
    ll s2_muls = run_stage(lo_allowed, lo_pivs);

    // Back-substitution of lo_pivs into B_cols!
    int dimB = int(B_cols.size());
    map<int, int> b2idx;
    for (int i = 0; i < dimB; ++i) b2idx[B_cols[i]] = i;
    unordered_map<int, vector<Fp2>> nf;
    for (int c : B_cols) {
        vector<Fp2> v(dimB, Fp2(0, 0));
        v[b2idx[c]] = Fp2(1, 0);
        nf[c] = std::move(v);
    }
    ll bs_muls = 0;
    for (int idx = int(lo_pivs.size()) - 1; idx >= 0; --idx) {
        int pc = lo_pivs[idx].first;
        const auto& pnorm = lo_pivs[idx].second;
        vector<Fp2> v(dimB, Fp2(0, 0));
        for (const auto& [jc, pv] : pnorm) {
            const auto& nj = nf.at(jc);
            for (int k = 0; k < dimB; ++k) {
                if (!nj[k].is_zero()) {
                    v[k] = v[k] - pv * nj[k];
                    ++bs_muls;
                }
            }
        }
        nf[pc] = std::move(v);
    }

    bool comm_ok = false, rec_ok = false;
    if (verify_stickelberger && dimB == 64) {
        auto build_M = [&](Mon4 sh) {
            vector<vector<Fp2>> M(64, vector<Fp2>(64, Fp2(0, 0)));
            for (int j = 0; j < 64; ++j) {
                Mon4 m = cols[B_cols[j]];
                Mon4 nm = {m[0] + sh[0], m[1] + sh[1], m[2] + sh[2], m[3] + sh[3]};
                const auto& vec = nf.at(c2i.at(nm));
                for (int i = 0; i < 64; ++i) M[i][j] = vec[i];
            }
            return M;
        };
        auto Mx = build_M({2, 0, 0, 0});
        auto My = build_M({0, 2, 0, 0});
        auto Mz = build_M({0, 0, 2, 0});
        auto mm = [&](const vector<vector<Fp2>>& A, const vector<vector<Fp2>>& B) {
            vector<vector<Fp2>> C(64, vector<Fp2>(64, Fp2(0, 0)));
            for (int i = 0; i < 64; ++i)
                for (int k = 0; k < 64; ++k) {
                    if (A[i][k].is_zero()) continue;
                    for (int j = 0; j < 64; ++j)
                        if (!B[k][j].is_zero()) C[i][j] = C[i][j] + A[i][k] * B[k][j];
                }
            return C;
        };
        comm_ok = (mm(Mx, My) == mm(My, Mx)) && (mm(Mx, Mz) == mm(Mz, Mx));

        // Verify true u_pt is an EXACT left eigenvector of Mx with eigenvalue u_pt[4]^2!
        Fp2 pws4[4][8];
        for (int k = 0; k < 4; ++k) {
            pws4[k][0] = Fp2(1, 0);
            for (int e = 1; e < 8; ++e) pws4[k][e] = pws4[k][e - 1] * u_pt[4 + k];
        }
        vector<Fp2> v_true(64);
        for (int i = 0; i < 64; ++i) {
            Mon4 m = cols[B_cols[i]];
            v_true[i] = (pws4[0][m[0]] * pws4[1][m[1]]) * (pws4[2][m[2]] * pws4[3][m[3]]);
        }
        Fp2 lam = u_pt[4] * u_pt[4];
        bool eig_ok = true;
        for (int j = 0; j < 64; ++j) {
            Fp2 lhs(0, 0);
            for (int i = 0; i < 64; ++i) lhs = lhs + v_true[i] * Mx[i][j];
            if (lhs != lam * v_true[j]) { eig_ok = false; break; }
        }
        rec_ok = eig_ok;
    }

    ll tot_muls = s1_muls + s2_muls + bs_muls;
    cout << "  [" << label << "]\n"
         << "    rk=" << rk << "/" << n_cols << " (S1=" << hi_pivs.size() << " hi + S2=" << lo_pivs.size()
         << " lo, dimB=" << dimB << ") | avg_nnz=" << avg_nnz << "\n"
         << "    EXACT F_{p^2} muls: S1=" << s1_muls << " + S2=" << s2_muls << " + backsub=" << bs_muls
         << " = TOTAL " << tot_muls << " (+ " << rk << " invs)"
         << (verify_stickelberger ? (string(" | comm=") + (comm_ok ? "TRUE" : "FALSE") + " eig_u=" + (rec_ok ? "EXACT" : "FAIL")) : "")
         << "\n" << flush;
    return {rk, n_cols, int(hi_pivs.size()), int(lo_pivs.size()), dimB, s1_muls, s2_muls, bs_muls, tot_muls, rk, avg_nnz, comm_ok, rec_ok};
}

int main() {
    auto t0 = chrono::steady_clock::now();
    init_p012();
    auto u_pt = find_smooth_point_fp2(20261213);

    for (int j = 0; j < 8; ++j) {
        Vec x{j & 1, (j >> 1) & 1, (j >> 2) & 1};
        w_wt[j] = {gram(x, x) & 3, gram(x, A_vec(x)) & 3, gram(x, A_vec(A_vec(x))) & 3};
    }
    for (int it = 1; it <= RUNS; ++it) {
        specialize(it + 1, it * it + it + 11);
        Series one{}; one[0] = 1;
        enumerate_d12(0, 0, {0, 0, 0}, one);
        record_mons = false;
        for (int b = 0; b < 64; ++b) {
            int lim = (N - (b % 4)) / 4;
            for (int k = 0; k <= lim; ++k) {
                blk_ech[b].add(blk_rows[b][k]);
                blk_rows[b][k].clear();
            }
        }
    }
    cout << "Extracted full I_12 in " << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s\n";

    Fp2 pws_u[8][13];
    for (int k = 0; k < 8; ++k) {
        pws_u[k][0] = Fp2(1, 0);
        for (int e = 1; e <= 12; ++e) pws_u[k][e] = pws_u[k][e - 1] * u_pt[k];
    }

    // Build column layouts for ODD cap=9 (420 cols) and EVEN cap=8 (295 cols) and EVEN cap=10 (581 cols)
    auto make_cols = [](int cap) {
        vector<Mon4> cols;
        map<Mon4, int> c2i;
        for (int deg = cap; deg >= 0; deg -= 2)
            for (auto m : shifts_of_deg4(deg)) { c2i[m] = int(cols.size()); cols.push_back(m); }
        return make_pair(cols, c2i);
    };
    auto [cols_odd9, c2i_odd9] = make_cols(9);
    auto [cols_even8, c2i_even8] = make_cols(8);
    auto [cols_even10, c2i_even10] = make_cols(10);

    // Collect BOTH standard echelon rows AND block-RREF (minimal support!) rows for each weight block!
    vector<vector<pair<int, Fp2>>> odd9_rows_echelon, odd9_rows_rref;
    vector<vector<pair<int, Fp2>>> even8_rows_rref, even10_rows_rref;
    map<int, int> odd9_per_blk, even8_per_blk;

    for (int b = 0; b < 64; ++b) {
        auto nsp = blk_ech[b].extract_nullspace_idx();
        int cols_b = blk_ech[b].cols;
        const auto& mons_b = blk_ech[b].mons;
        int blk_par = (mons_b[0][4] + mons_b[0][5] + mons_b[0][6] + mons_b[0][7]) & 1;

        // Sort block columns by DECREASING deg_{u4..u7}
        vector<int> col_ord(cols_b);
        for (int j = 0; j < cols_b; ++j) col_ord[j] = j;
        sort(col_ord.begin(), col_ord.end(), [&](int i, int j) {
            int di = mons_b[i][4] + mons_b[i][5] + mons_b[i][6] + mons_b[i][7];
            int dj = mons_b[j][4] + mons_b[j][5] + mons_b[j][6] + mons_b[j][7];
            if (di != dj) return di > dj;
            return i < j;
        });
        vector<int> inv_ord(cols_b);
        for (int pos = 0; pos < cols_b; ++pos) inv_ord[col_ord[pos]] = pos;

        // Compute RREF mod P of the nullspace!
        vector<Row> epiv(cols_b);
        vector<int> piv_pos;
        for (const auto& poly : nsp) {
            Row r(cols_b, 0);
            for (const auto& [j, cf] : poly) r[inv_ord[j]] = cf;
            for (int pos = 0; pos < cols_b; ++pos) {
                int f = r[pos];
                if (!f) continue;
                if (epiv[pos].empty()) {
                    int iv = invp(f);
                    for (int l = pos; l < cols_b; ++l) r[l] = mulp(r[l], iv);
                    epiv[pos] = std::move(r);
                    piv_pos.push_back(pos);
                    break;
                }
                const Row& pr = epiv[pos];
                int negf = P - f;
                for (int l = pos; l < cols_b; ++l) r[l] = int((r[l] + ll(negf) * pr[l]) % P);
            }
        }
        sort(piv_pos.begin(), piv_pos.end());

        // Helper to evaluate a row at u_0..u_3 and push to target row list
        auto eval_row = [&](const Row& rw, int start_pos, const map<Mon4, int>& c2i, vector<vector<pair<int, Fp2>>>& dst) {
            map<int, Fp2> acc;
            for (int l = start_pos; l < cols_b; ++l) {
                int cf = rw[l];
                if (!cf) continue;
                const Mon& m = mons_b[col_ord[l]];
                Fp2 v = (pws_u[0][m[0]] * pws_u[1][m[1]]) * (pws_u[2][m[2]] * pws_u[3][m[3]]);
                int ci = c2i.at({m[4], m[5], m[6], m[7]});
                acc[ci] = acc[ci] + v.mul_fp(cf);
            }
            vector<pair<int, Fp2>> sp;
            for (auto& [ci, val] : acc) if (!val.is_zero()) sp.push_back({ci, val});
            if (!sp.empty()) dst.push_back(std::move(sp));
        };

        // First collect standard (un-reduced) echelon rows for ODD cap=9
        for (int pos : piv_pos) {
            const Mon& m = mons_b[col_ord[pos]];
            int ld = m[4] + m[5] + m[6] + m[7];
            if (blk_par == 1 && ld <= 9) {
                eval_row(epiv[pos], pos, c2i_odd9, odd9_rows_echelon);
            }
        }

        // Now BACK-REDUCE epiv to full RREF (MUCH SPARSIFIER inside each block!!)
        for (int idx = int(piv_pos.size()) - 1; idx >= 0; --idx) {
            int p2 = piv_pos[idx];
            for (int i = 0; i < idx; ++i) {
                int p1 = piv_pos[i];
                int f = epiv[p1][p2];
                if (!f) continue;
                int negf = P - f;
                for (int l = p2; l < cols_b; ++l)
                    epiv[p1][l] = int((epiv[p1][l] + ll(negf) * epiv[p2][l]) % P);
            }
        }

        // ALSO: re-reduce the deg<=9 (or deg<=8) subspace by INCREASING u4..u7 sparsity (actually RREF on the
        // collapsed Mon4 projection!). Wait: first collect RREF rows directly!
        for (int pos : piv_pos) {
            const Mon& m = mons_b[col_ord[pos]];
            int ld = m[4] + m[5] + m[6] + m[7];
            if (blk_par == 1 && ld <= 9) {
                eval_row(epiv[pos], pos, c2i_odd9, odd9_rows_rref);
                odd9_per_blk[b]++;
            }
            if (blk_par == 0 && ld <= 8) {
                eval_row(epiv[pos], pos, c2i_even8, even8_rows_rref);
                eval_row(epiv[pos], pos, c2i_even10, even10_rows_rref);
                even8_per_blk[b]++;
            }
            if (blk_par == 0 && ld == 10) {
                eval_row(epiv[pos], pos, c2i_even10, even10_rows_rref);
            }
        }
    }

    cout << "\n=== 1. ODD cap=9 (PURE I_12 DIRECT, ZERO SHIFTS, 420 COLS, B_64^odd) ===\n";
    cout << "  Odd blocks contributing deg<=9 polys: " << odd9_per_blk.size() << " blocks, total=" << odd9_rows_rref.size() << " polys\n";
    run_two_stage_markowitz("ODD cap=9 (I_12 echelon)", odd9_rows_echelon, cols_odd9, 9, u_pt, true);
    run_two_stage_markowitz("ODD cap=9 (I_12 RREF)   ", odd9_rows_rref,    cols_odd9, 9, u_pt, true);

    cout << "\n=== 2. EVEN cap=8 (PURE I_12 DIRECT, 295 COLS, rk=224/295) ===\n";
    cout << "  Even blocks contributing deg<=8 polys: " << even8_per_blk.size() << " blocks, total=" << even8_rows_rref.size() << " polys\n";
    run_two_stage_markowitz("EVEN cap=8 (I_12 RREF, 224 rows -> 71 non-piv)", even8_rows_rref, cols_even8, 10, u_pt, false);

    // Check which 7 deg-8 monomials are missing and whether adding EVEN deg-10 (shifted or direct) closes cleanly!
    // Also add degree-2 shifts of even8_rows_rref into even10_rows_rref!
    auto even10_with_shifts = even10_rows_rref;
    for (const auto& r : even8_rows_rref) {
        for (const auto& sh : shifts_of_deg4(2)) {
            vector<pair<int, Fp2>> nr;
            nr.reserve(r.size());
            for (const auto& [ci, val] : r) {
                Mon4 m = cols_even8[ci];
                nr.push_back({c2i_even10.at({m[0]+sh[0], m[1]+sh[1], m[2]+sh[2], m[3]+sh[3]}), val});
            }
            sort(nr.begin(), nr.end(), [](auto& x, auto& y){ return x.first < y.first; });
            even10_with_shifts.push_back(std::move(nr));
        }
    }
    cout << "\n=== 3. EVEN cap=10 (I_12 + deg-2 shifts of deg-8, 581 COLS, B_64^even) ===\n";
    run_two_stage_markowitz("EVEN cap=10 (I_12 RREF + shifts)", even10_with_shifts, cols_even10, 10, u_pt, true);

    // BONUS CHECK: How many deg-10 rows do we REALLY need on top of EVEN cap=8 (224 rows) to kill the last 7 deg-8 cols?!
    // Note: in `even10_with_shifts`, Stage 1 eliminated `286 - 4 = 282` deg-10 cols.
    // What if we check EVEN cap=8's exact column nnz and test if ANY of the 224 rows are sparse?
    cout << "\nTotal elapsed: " << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s\n";
    return 0;
}
