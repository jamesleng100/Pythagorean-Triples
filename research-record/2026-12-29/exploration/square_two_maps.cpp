// Two arbitrary labels on the primes suffice for equal multisets.
// Compile with g++ -O2 -std=c++17 square_two_maps.cpp -o square_two_maps
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using namespace std;

constexpr int H = 1600;
constexpr int N = 5000000;
using Triple = array<vector<int>, 3>;

vector<Triple> triples;
vector<int> incident[H + 1];
vector<int> primes, trail;
int colour[H + 1];
long long nodes = 0;

void prepare() {
    vector<int> smallest(N + 1, 0);
    for (int p = 2; p <= N; ++p) {
        if (smallest[p]) continue;
        for (int n = p; n <= N; n += p)
            if (!smallest[n]) smallest[n] = p;
    }
    for (int m = 2; m*m < N; ++m) {
        for (int n = 1 + m%2; n < m; n += 2) {
            int x = m*m + 2*m*n - n*n;
            if (x > N) break;
            if (gcd(m,n) != 1) continue;
            int y = abs(m*m - 2*m*n - n*n);
            int z = m*m + n*n;
            if (!(0 < y && y < z && z < x &&
                  1LL*x*x + 1LL*y*y == 2LL*z*z))
                throw logic_error("invalid triple");

            Triple f;
            bool eligible = true;
            for (int i = 0; i < 3; ++i) {
                int t = i == 0 ? x : i == 1 ? y : z;
                while (t > 1) {
                    int p = smallest[t];
                    if (p > H || f[i].size() == 4) {
                        eligible = false;
                        break;
                    }
                    if (p%8 != 1 && p%8 != 5 && p%8 != 7)
                        throw logic_error("unexpected residue");
                    f[i].push_back(p);
                    t /= p;
                }
                if (!eligible) break;
            }
            if (!eligible || f[0].size() != f[1].size() ||
                f[0].size() != f[2].size()) continue;

            int id = triples.size();
            for (const auto &factors : f)
                for (int p : factors)
                    if (incident[p].empty() || incident[p].back() != id)
                        incident[p].push_back(id);
            triples.push_back(f);
        }
    }
    for (int p = 2; p <= H; ++p) {
        colour[p] = -1;
        if (!incident[p].empty()) primes.push_back(p);
    }
    stable_sort(primes.begin(), primes.end(), [](int a, int b) {
        return incident[a].size() > incident[b].size();
    });
}

// Set a label, recursively forcing any necessary further labels.
// Return false only after a contradiction.
bool impose(int p, int label) {
    if (colour[p] >= 0) return colour[p] == label;
    colour[p] = label;
    trail.push_back(p);
    for (int id : incident[p]) {
        // a[i] counts factors with label one.  If q is the only
        // unassigned prime, b[i] counts occurrences of q.
        int q = 0, a[3] = {}, b[3] = {};
        bool several = false;
        for (int i = 0; i < 3; ++i) {
            for (int u : triples[id][i]) {
                if (colour[u] >= 0) a[i] += colour[u];
                else if (q && q != u) several = true;
                else { q = u; ++b[i]; }
            }
        }
        if (several) continue;
        if (a[0] == a[1] && a[1] == a[2]) {
            if (!q || !impose(q, 1)) return false;
        } else if (a[0]+b[0] == a[1]+b[1] && a[1]+b[1] == a[2]+b[2]) {
            if (!impose(q, 0)) return false;
        }
    }
    return true;
}

bool avoiding_assignment(size_t i) {
    ++nodes;
    while (i < primes.size() && colour[primes[i]] >= 0) ++i;
    if (i == primes.size()) return true;
    size_t previous = trail.size();
    for (int label : {0,1}) {
        if (impose(primes[i],label) && avoiding_assignment(i+1))
            return true;
        while (trail.size() > previous) {
            colour[trail.back()] = -1;
            trail.pop_back();
        }
    }
    return false;
}

int main() {
    prepare();
    cout << primes.size() << " primes, " << triples.size() << " triples\n";
    bool avoiding = avoiding_assignment(0);
    cout << nodes << " search nodes\n";
    if (avoiding) {
        cout << "An avoiding assignment exists.\n";
        return 1;
    }
    cout << "Every assignment gives an equal-multiset triple.\n";
}
