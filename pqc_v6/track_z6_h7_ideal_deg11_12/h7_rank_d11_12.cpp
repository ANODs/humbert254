// Exact Hilbert function lower bounds (and nullspace extraction) for H_7 subset P^7
// in degrees 11 and 12 modulo a prime P (default 65537).
// C++17, zero external dependencies.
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
#define TARGET_DEG 11
#endif
#ifndef CUTOFF_N
#define CUTOFF_N 196
#endif
#ifndef NUM_RUNS
#define NUM_RUNS 24
#endif

constexpr int P = MODULUS;
constexpr int D_TARGET = TARGET_DEG;
constexpr int N = CUTOFF_N;
constexpr int S = N / 4 + 1;
constexpr int RUNS = NUM_RUNS;
constexpr int BOUND_ABC = 15; // 15^2 = 225 >= CUTOFF_N
static_assert(BOUND_ABC * BOUND_ABC >= N, "Increase BOUND_ABC");
static_assert(P > 3 && P <= 65537);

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
    int cols = 0, rk = 0, prod = 1;
    vector<Row> piv;
    void add(Row& row) {
        if (!cols) { cols = int(row.size()); piv.resize(cols); }
        if (rk == cols) return;
        for (int j = 0; j < cols; ++j) {
            int f = row[j];
            if (!f) continue;
            if (piv[j].empty()) {
                prod = int(ll(prod) * f % P);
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
};

Vec w[8];
Series th[8];

void specialize(int y, int z) {
    for (auto& t : th) t.fill(0);
    for (int a = -BOUND_ABC; a <= BOUND_ABC; ++a) {
        for (int b = -BOUND_ABC; b <= BOUND_ABC; ++b) {
            int ab = a * a + b * b;
            if (ab > N) continue;
            for (int c = -BOUND_ABC; c <= BOUND_ABC; ++c) {
                int n = ab + c * c;
                if (n > N) continue;
                Vec x{a + b - c, b + c, c};
                assert(n == gram(x, x));
                int j = (x[0] & 1) + 2 * (x[1] & 1) + 4 * (x[2] & 1);
                int e = gram(x, A(x)), f = gram(x, A(A(x)));
                assert((n % 4) == w[j][0] && (e & 3) == w[j][1] && (f & 3) == w[j][2]);
                int& cell = th[j][n / 4];
                cell = int((cell + ll(power(y, e)) * power(z, f)) % P);
            }
        }
    }
}

Echelon ranks[64];
array<Row, S> blocks[64];
int code(Vec r) { return r[0] + 4 * r[1] + 16 * r[2]; }

void enumerate(int d, int first, Vec r, const Series& s) {
    if (d == D_TARGET) {
        auto& m = blocks[code(r)];
        int lim = (N - r[0]) / 4;
        for (int i = 0; i <= lim; ++i) m[i].push_back(s[i]);
        return;
    }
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
        enumerate(d + 1, j, t, out);
    }
}

int main() {
    for (int i = 2; i * i <= P; ++i) if (P % i == 0) throw runtime_error("composite modulus");
    for (int j = 0; j < 8; ++j) {
        Vec x{j & 1, (j >> 1) & 1, (j >> 2) & 1};
        w[j] = {gram(x, x) & 3, gram(x, A(x)) & 3, gram(x, A(A(x))) & 3};
    }
    cout << "deg=" << D_TARGET << " modulus=" << P << " cutoff=" << N << " runs=" << RUNS << "\n" << flush;
    for (int it = 1; it <= RUNS; ++it) {
        int y = it + 1;
        int z = it * it + it + 11;
        assert(0 < y && y < P && 0 < z && z < P);
        specialize(y, z);
        Series one{};
        one[0] = 1;
        enumerate(0, 0, {0, 0, 0}, one);
        for (int b = 0; b < 64; ++b) {
            int lim = (N - (b % 4)) / 4;
            for (int k = 0; k <= lim; ++k) {
                Row& v = blocks[b][k];
                ranks[b].add(v);
                v.clear();
            }
        }
        if (it % 4 == 0 || it == RUNS) {
            int tot_c = 0, tot_r = 0;
            for (int b = 0; b < 64; ++b) { tot_c += ranks[b].cols; tot_r += ranks[b].rk; }
            cout << "  after run " << it << ": cols=" << tot_c << " rk=" << tot_r << " nullity=" << (tot_c - tot_r) << "\n" << flush;
        }
    }
    int tot_c = 0, tot_r = 0;
    cout << "weight cols rank nullity\n";
    for (int b = 0; b < 64; ++b) {
        int nul = ranks[b].cols - ranks[b].rk;
        tot_c += ranks[b].cols;
        tot_r += ranks[b].rk;
        cout << (b % 4) << ((b / 4) % 4) << (b / 16) << " " << ranks[b].cols << " " << ranks[b].rk << " " << nul << "\n";
    }
    cout << "SUMMARY deg=" << D_TARGET << " cols=" << tot_c << " rk=" << tot_r << " nullity=" << (tot_c - tot_r) << "\n";
    return 0;
}
