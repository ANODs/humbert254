// Test whether ANY polynomial in I_d(Y) separates the extraneous lines
// L_diag = [1:2:2:2:2:2:2:2] and L_coord = [1:2:0:0:0:0:0:0] across ALL 64 weight blocks!
// Works by checking if the monomial evaluation vector of pt increases the rank of the Fourier matrix.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

#ifndef MODULUS
#define MODULUS 65537
#endif
#ifndef TARGET_DEG
#define TARGET_DEG 12
#endif
#ifndef CUTOFF_N
#define CUTOFF_N 216
#endif
#ifndef NUM_RUNS
#define NUM_RUNS 28
#endif

constexpr int P = MODULUS;
constexpr int D_TARGET = TARGET_DEG;
constexpr int N = CUTOFF_N;
constexpr int S = N / 4 + 1;
constexpr int RUNS = NUM_RUNS;
constexpr int BOUND_ABC = 16;
static_assert(BOUND_ABC * BOUND_ABC >= N);

using Series = array<int, S>;
using Vec = array<int, 3>;
using Row = vector<int>;
using ll = int64_t;

Vec A(Vec v) { return {v[2], v[0] + 2 * v[2], v[1] - v[2]}; }
int gram(Vec x, Vec y) {
    return x[0] * (y[0] - y[1] + 2 * y[2])
         + x[1] * (-y[0] + 2 * y[1] - 3 * y[2])
         + x[2] * (2 * y[0] - 3 * y[1] + 6 * y[2]);
}
int power(int x, int n) {
    n %= P - 1;
    if (n < 0) n += P - 1;
    int a = 1;
    while (n) {
        if (n & 1) a = int(ll(a) * x % P);
        x = int(ll(x) * x % P);
        n >>= 1;
    }
    return a;
}

struct Echelon {
    int cols = 0, rk = 0;
    vector<Row> piv;
    void add(Row& row) {
        if (!cols) { cols = int(row.size()); piv.resize(cols); }
        if (rk == cols) return;
        for (int j = 0; j < cols; ++j) {
            int f = row[j];
            if (!f) continue;
            if (piv[j].empty()) {
                int inv = power(f, P - 2);
                for (int l = j; l < cols; ++l) row[l] = int(ll(row[l]) * inv % P);
                piv[j] = std::move(row);
                ++rk;
                return;
            }
            const Row& r = piv[j];
            for (int l = j; l < cols; ++l) row[l] = int((row[l] + ll(P - f) * r[l]) % P);
        }
    }
    bool in_rowspace(Row row) const {
        if (!cols) return true;
        for (int j = 0; j < cols; ++j) {
            int f = row[j];
            if (!f) continue;
            if (piv[j].empty()) return false;
            const Row& r = piv[j];
            for (int l = j; l < cols; ++l) row[l] = int((row[l] + ll(P - f) * r[l]) % P);
        }
        return true;
    }
};

Vec w[8];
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
                int e = gram(x, A(x)), f = gram(x, A(A(x)));
                int& cell = th[j][n / 4];
                cell = int((cell + ll(power(y, e)) * power(z, f)) % P);
            }
        }
}

Echelon ranks[64];
array<Row, S> blocks[64];
Row pt_diag[64], pt_coord[64], pt_diag3[64], pt_coord3[64];
bool record_pts = true;

void enumerate(int d, int first, Vec r, const Series& s, int v_d, int v_c, int v_d3, int v_c3) {
    if (d == D_TARGET) {
        int b = code(r);
        auto& m = blocks[b];
        int lim = (N - r[0]) / 4;
        for (int i = 0; i <= lim; ++i) m[i].push_back(s[i]);
        if (record_pts) {
            pt_diag[b].push_back(v_d);
            pt_coord[b].push_back(v_c);
            pt_diag3[b].push_back(v_d3);
            pt_coord3[b].push_back(v_c3);
        }
        return;
    }
    static const int P_DIAG[8]   = {1, 2, 2, 2, 2, 2, 2, 2};
    static const int P_COORD[8]  = {1, 2, 0, 0, 0, 0, 0, 0};
    static const int P_DIAG3[8]  = {1, 3, 3, 3, 3, 3, 3, 3};
    static const int P_COORD3[8] = {1, 3, 0, 0, 0, 0, 0, 0};
    for (int j = first; j < 8; ++j) {
        Vec t;
        for (int u = 0; u < 3; ++u) t[u] = (r[u] + w[j][u]) % 4;
        int carry = (r[0] + w[j][0]) / 4;
        int lim = (N - t[0]) / 4;
        Series out{};
        for (int k = carry; k <= lim; ++k) {
            ll v = 0;
            for (int h = 0; h <= k - carry; ++h) v += ll(s[h]) * th[j][k - carry - h];
            out[k] = int(v % P);
        }
        enumerate(d + 1, j, t, out,
                  int(ll(v_d) * P_DIAG[j] % P),
                  int(ll(v_c) * P_COORD[j] % P),
                  int(ll(v_d3) * P_DIAG3[j] % P),
                  int(ll(v_c3) * P_COORD3[j] % P));
    }
}

int main() {
    for (int j = 0; j < 8; ++j) {
        Vec x{j & 1, (j >> 1) & 1, (j >> 2) & 1};
        w[j] = {gram(x, x) & 3, gram(x, A(x)) & 3, gram(x, A(A(x))) & 3};
    }
    for (int it = 1; it <= RUNS; ++it) {
        specialize(it + 1, it * it + it + 11);
        Series one{}; one[0] = 1;
        enumerate(0, 0, {0, 0, 0}, one, 1, 1, 1, 1);
        record_pts = false;
        for (int b = 0; b < 64; ++b) {
            int lim = (N - (b % 4)) / 4;
            for (int k = 0; k <= lim; ++k) {
                ranks[b].add(blocks[b][k]);
                blocks[b][k].clear();
            }
        }
    }
    int tot_c = 0, tot_r = 0;
    int kill_diag = 0, kill_coord = 0, kill_diag3 = 0, kill_coord3 = 0;
    vector<int> kd_blks, kc_blks;
    for (int b = 0; b < 64; ++b) {
        tot_c += ranks[b].cols;
        tot_r += ranks[b].rk;
        if (!ranks[b].in_rowspace(pt_diag[b])) { kill_diag++; kd_blks.push_back(b); }
        if (!ranks[b].in_rowspace(pt_coord[b])) { kill_coord++; kc_blks.push_back(b); }
        if (!ranks[b].in_rowspace(pt_diag3[b])) kill_diag3++;
        if (!ranks[b].in_rowspace(pt_coord3[b])) kill_coord3++;
    }
    cout << "DEG=" << D_TARGET << " P=" << P << " cols=" << tot_c << " rk=" << tot_r << " nullity=" << (tot_c - tot_r) << "\n";
    cout << "  L_diag  [1:2:2:2:2:2:2:2] KILLED in " << kill_diag << "/64 blocks (pt3: " << kill_diag3 << "/64):";
    for (int b : kd_blks) cout << " " << (b%4) << ((b/4)%4) << (b/16);
    cout << "\n";
    cout << "  L_coord [1:2:0:0:0:0:0:0] KILLED in " << kill_coord << "/64 blocks (pt3: " << kill_coord3 << "/64):";
    for (int b : kc_blks) cout << " " << (b%4) << ((b/4)%4) << (b/16);
    cout << "\n";
    return 0;
}
