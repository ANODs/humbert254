// Test whether the Klein quartic CM points [(-7 +- sqrt(-7))/4 : 1 : ... : 1]
// and the spurious root [3 : 1 : ... : 1] survive ALL 64/64 weight blocks of I_12 mod 65521!
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

constexpr int P = 65521, D_TARGET = 12, N = 216, S = N / 4 + 1, RUNS = 24, BOUND_ABC = 15;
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
    n %= P - 1; if (n < 0) n += P - 1;
    int a = 1; while (n) { if (n & 1) a = int(ll(a) * x % P); x = int(ll(x) * x % P); n >>= 1; }
    return a;
}
struct Echelon {
    int cols = 0, rk = 0; vector<Row> piv;
    void add(Row& row) {
        if (!cols) { cols = int(row.size()); piv.resize(cols); }
        if (rk == cols) return;
        for (int j = 0; j < cols; ++j) {
            int f = row[j]; if (!f) continue;
            if (piv[j].empty()) {
                int inv = power(f, P - 2);
                for (int l = j; l < cols; ++l) row[l] = int(ll(row[l]) * inv % P);
                piv[j] = std::move(row); ++rk; return;
            }
            const Row& r = piv[j];
            for (int l = j; l < cols; ++l) row[l] = int((row[l] + ll(P - f) * r[l]) % P);
        }
    }
    bool in_rowspace(Row row) const {
        for (int j = 0; j < cols; ++j) {
            int f = row[j]; if (!f) continue;
            if (piv[j].empty()) return false;
            const Row& r = piv[j];
            for (int l = j; l < cols; ++l) row[l] = int((row[l] + ll(P - f) * r[l]) % P);
        }
        return true;
    }
};
Vec w[8]; Series th[8];
int code(Vec r) { return r[0] + 4 * r[1] + 16 * r[2]; }
void specialize(int y, int z) {
    for (auto& t : th) t.fill(0);
    for (int a = -BOUND_ABC; a <= BOUND_ABC; ++a)
        for (int b = -BOUND_ABC; b <= BOUND_ABC; ++b) {
            int ab = a * a + b * b; if (ab > N) continue;
            for (int c = -BOUND_ABC; c <= BOUND_ABC; ++c) {
                int n = ab + c * c; if (n > N) continue;
                Vec x{a + b - c, b + c, c};
                int j = (x[0] & 1) + 2 * (x[1] & 1) + 4 * (x[2] & 1);
                int e = gram(x, A(x)), f = gram(x, A(A(x)));
                int& cell = th[j][n / 4];
                cell = int((cell + ll(power(y, e)) * power(z, f)) % P);
            }
        }
}
Echelon ranks[64]; array<Row, S> blocks[64];
Row pt_cm1[64], pt_cm2[64], pt_3[64], pt_5[64], pt_cusp[64], pt_scusp[64];
bool rec = true;
// mod 65521: roots of 2a^2 + 7a + 7 == 0 are 24374 and 8383
void enumerate(int d, int first, Vec r, const Series& s, int v1, int v2, int v3, int v5, int vc, int vs) {
    if (d == D_TARGET) {
        int b = code(r);
        int lim = (N - r[0]) / 4;
        for (int i = 0; i <= lim; ++i) blocks[b][i].push_back(s[i]);
        if (rec) {
            pt_cm1[b].push_back(v1); pt_cm2[b].push_back(v2);
            pt_3[b].push_back(v3);   pt_5[b].push_back(v5);
            pt_cusp[b].push_back(vc); pt_scusp[b].push_back(vs);
        }
        return;
    }
    for (int j = first; j < 8; ++j) {
        Vec t; for (int u = 0; u < 3; ++u) t[u] = (r[u] + w[j][u]) % 4;
        int carry = (r[0] + w[j][0]) / 4, lim = (N - t[0]) / 4;
        Series out{};
        for (int k = carry; k <= lim; ++k) {
            ll v = 0; for (int h = 0; h <= k - carry; ++h) v += ll(s[h]) * th[j][k - carry - h];
            out[k] = int(v % P);
        }
        enumerate(d + 1, j, t, out,
                  j == 0 ? int(ll(v1) * 24374 % P) : v1,
                  j == 0 ? int(ll(v2) * 8383 % P) : v2,
                  j == 0 ? int(ll(v3) * 3 % P) : v3,
                  j == 0 ? int(ll(v5) * 5 % P) : v5,
                  j == 0 ? vc : 0, vs);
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
        enumerate(0, 0, {0, 0, 0}, one, 1, 1, 1, 1, 1, 1);
        rec = false;
        for (int b = 0; b < 64; ++b) {
            int lim = (N - (b % 4)) / 4;
            for (int k = 0; k <= lim; ++k) { ranks[b].add(blocks[b][k]); blocks[b][k].clear(); }
        }
    }
    int k_cm1=0, k_cm2=0, k_3=0, k_5=0, k_cusp=0, k_scusp=0;
    for (int b = 0; b < 64; ++b) {
        if (!ranks[b].in_rowspace(pt_cm1[b])) k_cm1++;
        if (!ranks[b].in_rowspace(pt_cm2[b])) k_cm2++;
        if (!ranks[b].in_rowspace(pt_3[b])) k_3++;
        if (!ranks[b].in_rowspace(pt_5[b])) k_5++;
        if (!ranks[b].in_rowspace(pt_cusp[b])) k_cusp++;
        if (!ranks[b].in_rowspace(pt_scusp[b])) k_scusp++;
    }
    cout << "DEG=12 mod 65521 blocks killing each point on L_diag:\n";
    cout << "  Cusp [1:0:...:0]                 : " << k_cusp << "/64 killed\n";
    cout << "  S-Cusp [1:1:...:1]               : " << k_scusp << "/64 killed\n";
    cout << "  Klein CM1 [(-7+sqrt(-7))/4:1..1] : " << k_cm1 << "/64 killed\n";
    cout << "  Klein CM2 [(-7-sqrt(-7))/4:1..1] : " << k_cm2 << "/64 killed\n";
    cout << "  Spurious root [3:1:...:1]        : " << k_3 << "/64 killed\n";
    cout << "  Spurious root [5:1:...:1]        : " << k_5 << "/64 killed\n";
    return 0;
}
