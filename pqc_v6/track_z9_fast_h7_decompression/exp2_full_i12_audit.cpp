// Track Z9 — Experiment 2:
// Exact full-I_12 (all 64 weight blocks = 5,844 polynomials) audit over F_{65537^2}
// on Avenue A (u_0..u_3 fixed), testing EVEN caps (6, 8, 10, 12) and ODD caps (5, 7, 9, 11)!
// Also tests ALL 6 F_21-orbits of 4-coordinate projections AND checks whether I_12 closes B_64
// at EVEN cap=8 (295 cols), EVEN cap=10 (581 cols), ODD cap=7 (200 cols), or ODD cap=9 (420 cols)!
//
// Compile & run:
//   g++ -O3 -std=c++17 exp2_full_i12_audit.cpp -o exp2_full_i12_audit && ./exp2_full_i12_audit
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;

constexpr int P = 65537;
constexpr int D_TARGET = 12;
constexpr int N = 216;
constexpr int S = N / 4 + 1;
constexpr int RUNS = 18; // Track Z6 verified full rank 44,544 (nullity 5,844) already at run 16!
constexpr int BOUND_ABC = 15;
static_assert(BOUND_ABC * BOUND_ABC >= N);

using ll = int64_t;
using Series = array<int, S>;
using Vec = array<int, 3>;
using Row = vector<int>;
using Mon = array<int, 8>;
using Mon4 = array<int, 4>;

// =========================================================================
// F_P and F_{P^2} = F_P[w]/(w^2 - 3) (3 is primitive root mod 65537, so QNR)
// =========================================================================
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
    int a, b; // a + b*w, w^2 = 3
    Fp2(int a_ = 0, int b_ = 0) : a((a_ % P + P) % P), b((b_ % P + P) % P) {}
    bool is_zero() const { return a == 0 && b == 0; }
    bool operator==(const Fp2& o) const { return a == o.a && b == o.b; }
    Fp2 operator+(const Fp2& o) const { return Fp2(addp(a, o.a), addp(b, o.b)); }
    Fp2 operator-(const Fp2& o) const { return Fp2(subp(a, o.a), subp(b, o.b)); }
    Fp2 operator-() const { return Fp2(a ? P - a : 0, b ? P - b : 0); }
    Fp2 operator*(const Fp2& o) const {
        int r0 = int((ll(a) * o.a + 3LL * b * o.b) % P);
        int r1 = int((ll(a) * o.b + ll(b) * o.a) % P);
        return Fp2(r0, r1);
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
    // Tonelli-Shanks for P = 2^16 + 1, z = 3
    int s = 16, c = 3, t = x, r = x; // q=1 -> (q+1)/2 = 1
    int m = s;
    while (t != 1) {
        int i = 1, tt = mulp(t, t);
        while (tt != 1) { tt = mulp(tt, tt); ++i; }
        int b = c;
        for (int k = 0; k < m - i - 1; ++k) b = mulp(b, b);
        m = i;
        c = mulp(b, b);
        t = mulp(t, c);
        r = mulp(r, b);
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
    assert(out * out == z);
    return true;
}

// =========================================================================
// H_7 smooth point generator over F_{65537^2}
// =========================================================================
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
    assert(mulp(i_val, i_val) == P - 1);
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
    for (int s : {1, 2, 4}) {
        for (int i = 0; i < 8; i += 2 * s) {
            for (int j = i; j < i + s; ++j) {
                Fp2 u = a[j], w = a[j + s];
                a[j] = u + w;
                a[j + s] = u - w;
            }
        }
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
    array<Fp2, 8> r;
    r[0] = Fp2(1, 0);
    for (int a = 1; a < 8; ++a) {
        if (!sqrt_fp2(u2[a] * inv0, r[a])) return false;
    }
    int found = 0;
    array<Fp2, 8> best{};
    for (int s = 0; s < 16; ++s) {
        auto c = r;
        if (s & 1) c[3] = -c[3];
        if (s & 2) c[5] = -c[5];
        if (s & 4) c[6] = -c[6];
        if (s & 8) c[7] = -c[7];
        auto v = eval_p012(c);
        if (v[0] == v[1] && v[1] == v[2] && check_full10(c)) {
            best = c;
            ++found;
        }
    }
    if (found >= 1) { out = best; return true; }
    return false;
}

array<Fp2, 8> find_smooth_point_fp2() {
    mt19937 rng(20261213);
    int c1 = 0, c2 = 0, c3 = 0;
    for (int outer = 0; outer < 20000; ++outer) {
        Fp2 t(int(rng() % (P - 2)) + 1, int(rng() % (P - 2)) + 1);
        Fp2 t2 = t * t, t3 = t2 * t;
        array<Fp2, 8> u = {Fp2(1, 0), t, t2, t, t2, t3, t2, t};
        array<Fp2, 8> u1, u2, u3;
        bool ok1 = false;
        for (int b = 2; b < 8; ++b) { if (step_h7(u, b, u1)) { ok1 = true; break; } }
        if (!ok1) continue;
        ++c1;
        for (int b = 0; b < 8; ++b) {
            if (step_h7(u1, b, u2)) {
                ++c2;
                for (int b3 = 0; b3 < 8; ++b3) {
                    if (step_h7(u2, b3, u3)) {
                        ++c3;
                        bool all_diff = true;
                        for (int i = 0; i < 8; ++i)
                            for (int j = i + 1; j < 8; ++j)
                                if (u3[i] == u3[j] || u3[i] == -u3[j]) all_diff = false;
                        if (all_diff) {
                            Fp2 inv0 = u3[0].inv();
                            for (int a = 0; a < 8; ++a) u3[a] = u3[a] * inv0;
                            assert(check_full10(u3));
                            cout << "  (found smooth pt at outer=" << outer << ", c1=" << c1 << ", c2=" << c2 << ", c3=" << c3 << ")\n";
                            return u3;
                        }
                    }
                }
            }
        }
    }
    throw runtime_error("Failed: c1=" + to_string(c1) + " c2=" + to_string(c2) + " c3=" + to_string(c3));
}

// =========================================================================
// Full I_12 extraction across ALL 64 weight blocks (mod 65537)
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
    // Extract nullspace basis vectors (each as sparse list of (Mon, coeff))
    vector<vector<pair<Mon, int>>> extract_nullspace() {
        // RREF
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
        vector<vector<pair<Mon, int>>> out;
        out.reserve(free_cols.size());
        for (int fc : free_cols) {
            vector<pair<Mon, int>> poly;
            poly.push_back({mons[fc], 1});
            for (int j = 0; j < cols; ++j) {
                if (!piv[j].empty() && piv[j][fc] != 0) {
                    poly.push_back({mons[j], P - piv[j][fc]});
                }
            }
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

// =========================================================================
// Sparse F_{P^2} echelon for Avenue A analysis
// =========================================================================
vector<Mon4> shifts_of_deg4(int d) {
    vector<Mon4> out;
    for (int a = 0; a <= d; ++a)
        for (int b = 0; b <= d - a; ++b)
            for (int c = 0; c <= d - a - b; ++c)
                out.push_back({a, b, c, d - a - b - c});
    return out;
}

struct SparseRowFp2 {
    vector<pair<int, Fp2>> entries; // sorted by col index
};

void run_cap_test(
    const string& label,
    const vector<vector<pair<Mon4, Fp2>>>& base_polys, // already evaluated at u0..u3, each pure parity
    int parity,
    int cap,
    bool allow_shifts
) {
    vector<Mon4> cols;
    map<Mon4, int> c2i;
    for (int deg = cap; deg >= 0; deg -= 2) {
        for (auto m : shifts_of_deg4(deg)) {
            c2i[m] = int(cols.size());
            cols.push_back(m);
        }
    }
    int n_cols = int(cols.size());

    // Build rows
    vector<vector<pair<int, Fp2>>> rows;
    for (const auto& bp : base_polys) {
        if (bp.empty()) continue;
        int f_par = (bp[0].first[0] + bp[0].first[1] + bp[0].first[2] + bp[0].first[3]) & 1;
        int md = 0;
        for (const auto& [m, _] : bp) md = max(md, m[0] + m[1] + m[2] + m[3]);
        if (md > cap) continue;
        if (!allow_shifts) {
            if (f_par != parity) continue;
            vector<pair<int, Fp2>> r;
            r.reserve(bp.size());
            for (const auto& [m, val] : bp) r.push_back({c2i[m], val});
            sort(r.begin(), r.end(), [](auto& x, auto& y) { return x.first < y.first; });
            rows.push_back(std::move(r));
        } else {
            int start_sd = (f_par == parity) ? 0 : 1;
            for (int sd = start_sd; sd <= cap - md; sd += 2) {
                for (const auto& sh : shifts_of_deg4(sd)) {
                    vector<pair<int, Fp2>> r;
                    r.reserve(bp.size());
                    for (const auto& [m, val] : bp) {
                        Mon4 nm = {m[0] + sh[0], m[1] + sh[1], m[2] + sh[2], m[3] + sh[3]};
                        r.push_back({c2i[nm], val});
                    }
                    sort(r.begin(), r.end(), [](auto& x, auto& y) { return x.first < y.first; });
                    rows.push_back(std::move(r));
                }
            }
        }
    }

    // Sort rows by (-min_col, nnz) to minimize fill while keeping highest-deg pivots first
    vector<int> order(rows.size());
    for (size_t i = 0; i < rows.size(); ++i) order[i] = int(i);
    sort(order.begin(), order.end(), [&](int i, int j) {
        int ci = rows[i][0].first, cj = rows[j][0].first;
        if (ci != cj) return ci > cj;
        return rows[i].size() < rows[j].size();
    });

    // Dense-accumulator Gaussian elimination over F_{P^2}
    vector<vector<pair<int, Fp2>>> pivs(n_cols);
    vector<bool> has_piv(n_cols, false);
    int rk = 0;
    vector<Fp2> dense(n_cols);
    vector<int> nz_idx;
    nz_idx.reserve(n_cols);

    for (int ri : order) {
        if (rk == n_cols) break;
        for (auto& [c, v] : rows[ri]) { dense[c] = v; nz_idx.push_back(c); }
        int c = rows[ri][0].first;
        // Find pivot by scanning from c onwards (actually any fill is > c!)
        while (c < n_cols) {
            if (dense[c].is_zero()) { ++c; continue; }
            if (has_piv[c]) {
                Fp2 fac = dense[c];
                dense[c] = Fp2(0, 0);
                for (const auto& [jc, bv] : pivs[c]) {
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
                pivs[c] = std::move(pnorm);
                has_piv[c] = true;
                ++rk;
                break;
            }
        }
        for (int idx : nz_idx) dense[idx] = Fp2(0, 0);
        nz_idx.clear();
    }

    map<int, int> non_piv_by_deg;
    for (int c = 0; c < n_cols; ++c) {
        if (!has_piv[c]) {
            auto m = cols[c];
            non_piv_by_deg[m[0] + m[1] + m[2] + m[3]]++;
        }
    }
    cout << "  [" << label << "] rows=" << rows.size() << " cols=" << n_cols
         << " rk=" << rk << " nul=" << (n_cols - rk) << " | non_piv={";
    bool first = true;
    for (auto& [dg, cnt] : non_piv_by_deg) {
        if (!first) cout << ", ";
        cout << dg << ":" << cnt;
        first = false;
    }
    cout << "}\n" << flush;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    init_p012();
    auto u_pt = find_smooth_point_fp2();
    cout << "Found smooth H_7(F_{65537^2}) point in "
         << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s\n" << flush;

    // 1. Extract ALL 64 weight blocks of full I_12 mod 65537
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
    int tot_c = 0, tot_r = 0;
    for (int b = 0; b < 64; ++b) { tot_c += blk_ech[b].cols; tot_r += blk_ech[b].rk; }
    cout << "Extracted full I_12 (mod 65537) in "
         << chrono::duration<double>(chrono::steady_clock::now() - t0).count()
         << "s: cols=" << tot_c << " rk=" << tot_r << " nullity=" << (tot_c - tot_r) << "\n" << flush;
    assert(tot_c == 50388 && tot_r == 44544 && (tot_c - tot_r) == 5844);

    // Precompute powers of u_pt for vanishing check & evaluation at u_0..u_3
    Fp2 pws_u[8][13];
    for (int k = 0; k < 8; ++k) {
        pws_u[k][0] = Fp2(1, 0);
        for (int e = 1; e <= 12; ++e) pws_u[k][e] = pws_u[k][e - 1] * u_pt[k];
    }

    // 2. For each of the 64 blocks:
    //    (a) Verify 100% vanishing on u_pt
    //    (b) Re-echelonize nullspace by DECREASING deg_{u4..u7} to find ALL low-u47-degree equations in I_12!
    map<pair<int, int>, int> lead_deg_hist; // (parity, lead_deg_u47) -> count across all 5,844 polys
    vector<vector<pair<Mon4, Fp2>>> all_eval_polys;
    all_eval_polys.reserve(5844);
    int nz_check = 0;

    for (int b = 0; b < 64; ++b) {
        auto nsp = blk_ech[b].extract_nullspace();
        // Check parity of block b!
        int cols_b = blk_ech[b].cols;
        const auto& mons_b = blk_ech[b].mons;
        int blk_par = (mons_b[0][4] + mons_b[0][5] + mons_b[0][6] + mons_b[0][7]) & 1;
        for (const auto& m : mons_b) {
            assert(((m[4] + m[5] + m[6] + m[7]) & 1) == blk_par);
        }
        // Verify vanishing on u_pt
        for (const auto& poly : nsp) {
            Fp2 acc(0, 0);
            for (const auto& [m, cf] : poly) {
                Fp2 pr(1, 0);
                for (int k = 0; k < 8; ++k) if (m[k]) pr = pr * pws_u[k][m[k]];
                acc = acc + pr.mul_fp(cf);
            }
            if (!acc.is_zero()) ++nz_check;
        }
        // Re-echelonize this block's nullspace (mod P) by DECREASING deg_{u4..u7}!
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

        // Map mon -> col idx in block
        map<Mon, int> m2j;
        for (int j = 0; j < cols_b; ++j) m2j[mons_b[j]] = j;

        vector<Row> epiv(cols_b);
        for (const auto& poly : nsp) {
            Row r(cols_b, 0);
            for (const auto& [m, cf] : poly) r[inv_ord[m2j[m]]] = cf;
            for (int pos = 0; pos < cols_b; ++pos) {
                int f = r[pos];
                if (!f) continue;
                if (epiv[pos].empty()) {
                    int iv = invp(f);
                    for (int l = pos; l < cols_b; ++l) r[l] = mulp(r[l], iv);
                    epiv[pos] = std::move(r);
                    int ld = mons_b[col_ord[pos]][4] + mons_b[col_ord[pos]][5]
                           + mons_b[col_ord[pos]][6] + mons_b[col_ord[pos]][7];
                    lead_deg_hist[{blk_par, ld}]++;
                    break;
                }
                const Row& pr = epiv[pos];
                int negf = P - f;
                for (int l = pos; l < cols_b; ++l) r[l] = int((r[l] + ll(negf) * pr[l]) % P);
            }
        }

        // Evaluate EVERY symbolic-deg-reduced basis polynomial at u_0..u_3!
        for (int pos = 0; pos < cols_b; ++pos) {
            if (epiv[pos].empty()) continue;
            map<Mon4, Fp2> acc_k4;
            for (int l = pos; l < cols_b; ++l) {
                int cf = epiv[pos][l];
                if (!cf) continue;
                const Mon& m = mons_b[col_ord[l]];
                Fp2 v = (pws_u[0][m[0]] * pws_u[1][m[1]]) * (pws_u[2][m[2]] * pws_u[3][m[3]]);
                Mon4 k4 = {m[4], m[5], m[6], m[7]};
                acc_k4[k4] = acc_k4[k4] + v.mul_fp(cf);
            }
            vector<pair<Mon4, Fp2>> bp;
            for (auto& [k4, val] : acc_k4) if (!val.is_zero()) bp.push_back({k4, val});
            if (!bp.empty()) all_eval_polys.push_back(std::move(bp));
        }
    }
    cout << "Verified 5,844/5,844 full I_12 vanishing on u_pt: nonzero=" << nz_check << "\n";
    assert(nz_check == 0);

    cout << "\n=== Symbolic (parity, lead deg_{u4..u7}) across ALL 5,844 polynomials of I_12 ===\n";
    for (auto& [k, cnt] : lead_deg_hist) {
        cout << "  parity=" << (k.first ? "ODD " : "EVEN") << ", deg_{u4..u7}=" << k.second << ": " << cnt << " polys\n";
    }

    cout << "\n=== FULL I_12 (NO shifts — ONLY pure I_12 equations with deg_{u4..u7} <= cap!) ===\n";
    run_cap_test("EVEN cap=6  (I_12 direct)", all_eval_polys, 0, 6, false);
    run_cap_test("EVEN cap=8  (I_12 direct)", all_eval_polys, 0, 8, false);
    run_cap_test("EVEN cap=10 (I_12 direct)", all_eval_polys, 0, 10, false);
    run_cap_test("EVEN cap=12 (I_12 direct)", all_eval_polys, 0, 12, false);
    run_cap_test("ODD  cap=5  (I_12 direct)", all_eval_polys, 1, 5, false);
    run_cap_test("ODD  cap=7  (I_12 direct)", all_eval_polys, 1, 7, false);
    run_cap_test("ODD  cap=9  (I_12 direct)", all_eval_polys, 1, 9, false);
    run_cap_test("ODD  cap=11 (I_12 direct)", all_eval_polys, 1, 11, false);

    cout << "\n=== FULL I_12 + Affine Shifts (all parity-compatible shifts with deg_{u4..u7} <= cap!) ===\n";
    run_cap_test("EVEN cap=8  (I_12 + shifts)", all_eval_polys, 0, 8, true);
    run_cap_test("EVEN cap=10 (I_12 + shifts)", all_eval_polys, 0, 10, true);
    run_cap_test("EVEN cap=12 (I_12 + shifts)", all_eval_polys, 0, 12, true);
    run_cap_test("ODD  cap=7  (I_12 + shifts)", all_eval_polys, 1, 7, true);
    run_cap_test("ODD  cap=9  (I_12 + shifts)", all_eval_polys, 1, 9, true);
    run_cap_test("ODD  cap=11 (I_12 + shifts)", all_eval_polys, 1, 11, true);

    cout << "\nTotal elapsed: "
         << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s\n";
    return 0;
}
