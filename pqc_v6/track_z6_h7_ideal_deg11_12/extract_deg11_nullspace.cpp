// Extract exact nullspace basis of weight block (0,0,0) (and any chosen block) at degree 11 mod P!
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
#ifndef TARGET_WEIGHT
#define TARGET_WEIGHT 0
#endif

constexpr int P = MODULUS;
constexpr int D_TARGET = 11;
constexpr int N = 196;
constexpr int S = N / 4 + 1;
constexpr int RUNS = 18;
constexpr int BOUND_ABC = 14;
static_assert(BOUND_ABC * BOUND_ABC >= N);

using Series = array<int, S>;
using Vec = array<int, 3>;
using Row = vector<int>;
using Mon = array<int, 8>;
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

vector<Mon> mons;
Mon cur_mon{};
array<Row, S> blk;
bool record_mons = true;

void enumerate(int d, int first, Vec r, const Series& s) {
    if (d == D_TARGET) {
        if (code(r) == TARGET_WEIGHT) {
            if (record_mons) mons.push_back(cur_mon);
            int lim = (N - r[0]) / 4;
            for (int i = 0; i <= lim; ++i) blk[i].push_back(s[i]);
        }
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
        cur_mon[j]++;
        enumerate(d + 1, j, t, out);
        cur_mon[j]--;
    }
}

int main() {
    for (int j = 0; j < 8; ++j) {
        Vec x{j & 1, (j >> 1) & 1, (j >> 2) & 1};
        w[j] = {gram(x, x) & 3, gram(x, A(x)) & 3, gram(x, A(A(x))) & 3};
    }
    int cols = 0, rk = 0;
    vector<Row> piv;
    int r0 = TARGET_WEIGHT % 4;
    int lim = (N - r0) / 4;
    for (int it = 1; it <= RUNS; ++it) {
        specialize(it + 1, it * it + it + 11);
        Series one{}; one[0] = 1;
        enumerate(0, 0, {0, 0, 0}, one);
        record_mons = false;
        if (!cols) { cols = int(mons.size()); piv.resize(cols); }
        for (int k = 0; k <= lim; ++k) {
            Row& row = blk[k];
            if (rk < cols) {
                for (int j = 0; j < cols; ++j) {
                    int f = row[j];
                    if (!f) continue;
                    if (piv[j].empty()) {
                        int inv = power(f, P - 2);
                        for (int l = j; l < cols; ++l) row[l] = int(ll(row[l]) * inv % P);
                        piv[j] = std::move(row);
                        ++rk;
                        break;
                    }
                    const Row& r = piv[j];
                    for (int l = j; l < cols; ++l) row[l] = int((row[l] + ll(P - f) * r[l]) % P);
                }
            }
            blk[k].clear();
        }
    }
    // Convert piv to RREF
    for (int j = cols - 1; j >= 0; --j) {
        if (piv[j].empty()) continue;
        for (int i = 0; i < j; ++i) {
            if (piv[i].empty()) continue;
            int f = piv[i][j];
            if (!f) continue;
            for (int l = j; l < cols; ++l)
                piv[i][l] = int((piv[i][l] + ll(P - f) * piv[j][l]) % P);
        }
    }
    vector<int> free_cols;
    for (int j = 0; j < cols; ++j) if (piv[j].empty()) free_cols.push_back(j);
    cerr << "Weight " << TARGET_WEIGHT << ": cols=" << cols << " rk=" << rk << " nullity=" << free_cols.size() << "\n";
    cout << P << " " << cols << " " << free_cols.size() << "\n";
    for (int j = 0; j < cols; ++j) {
        for (int u = 0; u < 8; ++u) cout << mons[j][u] << (u == 7 ? '\n' : ' ');
    }
    for (int fc : free_cols) {
        Row vec(cols, 0);
        vec[fc] = 1;
        for (int j = 0; j < cols; ++j) {
            if (!piv[j].empty()) vec[j] = (P - piv[j][fc]) % P;
        }
        for (int j = 0; j < cols; ++j) cout << vec[j] << (j + 1 == cols ? '\n' : ' ');
    }
    return 0;
}
