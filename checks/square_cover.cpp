// Check that the progressions in square_cover.txt forbid the two-element
// sets of missing positions in Theorem 2.6. Only integer arithmetic is used.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using namespace std;
using Triple = array<int, 3>;
using Pattern = array<unsigned short, 3>;
constexpr int full = (1 << 10) - 1;

struct Constraint {
    Triple vertex;
    vector<Pattern> allowed;
};

vector<int> pairs, size_of_domain, height;
vector<Constraint> constraints;
vector<vector<int>> incident;
long long nodes = 0;

int bits(int x) {
    int n = 0;
    while (x) {
        n += x % 2;
        x /= 2;
    }
    return n;
}

int translate(int mask, int shift) {
    int result = 0;
    for (int j = 0; j < 5; ++j)
        if ((mask >> j) & 1)
            result |= 1 << ((j+shift) % 5);
    return result;
}

void prepare() {
    for (int i = 0; i < 32; ++i)
        if (bits(i) == 2) pairs.push_back(i);
    for (int i = 0; i <= full; ++i)
        size_of_domain.push_back(bits(i));

    map<int, int> index;
    Triple t;
    while (cin >> t[0] >> t[1] >> t[2]) {
        int x = t[0], y = t[1], z = t[2];
        if (!(0 < x && x < z && z < y && y <= 1500 &&
              x*x+y*y == 2*z*z))
            throw logic_error("Invalid progression");

        Constraint row;
        Triple shift{};
        for (int j = 0; j < 3; ++j) {
            int b = t[j];
            while (b % 31 == 0) {
                b = b / 31 * 25;
                ++shift[j];
            }
            if (!index.count(b)) {
                int id = int(index.size());
                index[b] = id;
                height.push_back(0);
                incident.emplace_back();
            }
            int v = index.at(b);
            row.vertex[j] = v;
            height[v] = max(height[v], shift[j]);
            incident[v].push_back(int(constraints.size()));
        }

        // Enumerate every possible local assignment, including all choices
        // when a base occurs twice. A repeated base has just one label.
        for (int i = 0; i < 1000; ++i) {
            Triple a = {i%10, i/10%10, i/100};
            int covered = 0;
            bool ok = true;
            Pattern mask;
            for (int j = 0; j < 3; ++j) {
                for (int k = 0; k < j; ++k)
                    if (row.vertex[j] == row.vertex[k] && a[j] != a[k])
                        ok = false;
                covered |= translate(pairs[a[j]], shift[j]);
                mask[j] = 1 << a[j];
            }
            if (ok && covered == 31)
                row.allowed.push_back(mask);
        }
        constraints.push_back(row);
    }
    int windows = 0;
    for (int h : height) {
        if (h != 0 && h != 1) throw logic_error("Unexpected height");
        windows += 1+h;
    }
    cout << constraints.size() << " progressions, " << height.size()
         << " bases, " << windows << " windows\n";
    if (int(constraints.size()) != 138 || height.size() != 103 || windows != 115)
        throw logic_error("Unexpected input");
}

bool propagate(vector<int>& domain, int chosen) {
    vector<int> pending{chosen};
    while (!pending.empty()) {
        int v = pending.back();
        pending.pop_back();
        for (int i : incident[v]) {
            const auto& row = constraints[i];
            const auto& a = row.vertex;
            int f = domain[a[0]], g = domain[a[1]], h = domain[a[2]];
            Triple keep{};
            for (auto m : row.allowed) {
                if ((f & m[0]) && (g & m[1]) && (h & m[2])) {
                    keep[0] |= m[0];
                    keep[1] |= m[1];
                    keep[2] |= m[2];
                }
            }
            for (int j = 0; j < 3; ++j) {
                int u = a[j];
                if (!keep[j]) return false;
                if (domain[u] != keep[j]) {
                    domain[u] = keep[j];
                    pending.push_back(u);
                }
            }
        }
    }
    return true;
}

bool possible(const vector<int>& domain) {
    const bool first = ++nodes == 1;
    int chosen = -1, best = -1;
    for (int u = 0; u < int(domain.size()); ++u) {
        int n = size_of_domain[domain[u]];
        if (n == 0) return false;
        if (n == 1) continue;
        int score = 100*int(incident[u].size()) + 600/n;
        if (score > best) {
            chosen = u;
            best = score;
        }
    }
    if (chosen == -1) return true;
    for (int j = 0; j < 10; ++j) {
        if (!(domain[chosen] & (1 << j))) continue;
        // A common cyclic translation preserves every covering condition.
        if (first && pairs[j] != 3 && pairs[j] != 5) continue;
        auto next = domain;
        next[chosen] = 1 << j;
        if (propagate(next, chosen) && possible(next)) return true;
    }
    return false;
}

int main() {
    prepare();
    bool ok = possible(vector<int>(height.size(), full));
    cout << nodes << " search nodes\n";
    if (ok) {
        cout << "A covering assignment exists.\n";
        return 1;
    }
    cout << "Every assignment misses a residue on some progression.\n";
}
