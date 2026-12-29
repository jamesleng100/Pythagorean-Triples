// Exhaustive verifier for checks/square_thirds.txt. Build with make check-thirds.
// The recursion has depth 50. A branch is discarded only on a completed
// monochromatic triple, or by the symmetry of negating all residues mod 3.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using Bits = std::uint64_t;

void require(bool ok) {
    if (!ok) throw std::runtime_error("Invalid certificate");
}

bool prime(int n) {
    if (n < 2) return false;
    for (int i = 2; i <= n / i; ++i)
        if (n % i == 0) return false;
    return true;
}

struct Entry {
    // Each exponent is reduced modulo 3. The two masks contain primes
    // with exponent 1 and exponent 2, respectively.
    Bits first = 0, second = 0;

    int colour(Bits ones, Bits twos) const {
        int positive = __builtin_popcountll((first & ones) | (second & twos));
        int negative = __builtin_popcountll((first & twos) | (second & ones));
        return (positive + 2 * negative) % 3;
    }
};

struct Test {
    // The last prime of a primitive triple divides only one entry.
    // Put that entry last here, and record its exponent.
    Entry left, right, last;
    int exponent;

    int forbidden(Bits ones, Bits twos) const {
        int c = left.colour(ones, twos);
        if (right.colour(ones, twos) != c) return 0;
        int known = last.colour(ones, twos);
        // Both 1 and 2 are their own inverses modulo 3.
        int value = (exponent * (3 + c - known)) % 3;
        return 1 << value;
    }
};

std::vector<std::vector<Test>> tests;
std::uint64_t visited = 0;

bool has_avoiding_assignment(unsigned i, Bits ones, Bits twos) {
    ++visited;
    if (i == tests.size()) return true;
    // The first nonzero prime colour can be taken equal to 1.
    int allowed = (ones == 0 && twos == 0) ? 3 : 7;
    for (const auto &test : tests[i]) {
        allowed &= ~test.forbidden(ones, twos);
        if (!allowed) return false;
    }
    Bits bit = Bits{1} << i;
    if ((allowed & 1) && has_avoiding_assignment(i + 1, ones, twos)) return true;
    if ((allowed & 2) && has_avoiding_assignment(i + 1, ones | bit, twos)) return true;
    if ((allowed & 4) && has_avoiding_assignment(i + 1, ones, twos | bit)) return true;
    return false;
}

int main() {
    int n = 0, m = 0;
    std::cin >> n >> m;
    require(n == 50 && m == 425);
    std::vector<int> primes(n);
    for (int &p : primes) {
        std::cin >> p;
        require(prime(p));
    }
    require(std::set<int>(primes.begin(), primes.end()).size() == primes.size());
    tests.resize(n);
    std::set<std::array<std::int64_t,3>> seen;
    for (int j = 0; j < m; ++j) {
        std::int64_t x = 0, y = 0, z = 0;
        std::cin >> x >> y >> z;
        require(0 < x && x < z && z < y && y <= 41720441);
        require(x*x + y*y == 2*z*z && seen.insert({x,y,z}).second);
        std::array<std::int64_t,3> entries{x,y,z};
        Entry terms[3];
        int index = -1, position = -1, exponent = 0;
        for (int i = 0; i < n; ++i) {
            for (int k = 0; k < 3; ++k) {
                int e = 0;
                while (entries[k] % primes[i] == 0) {
                    ++e;
                    entries[k] /= primes[i];
                }
                if (e % 3 == 0) continue;
                require(index != i);
                index = i;
                position = k;
                exponent = e % 3;
                if (exponent == 1) terms[k].first |= Bits{1} << i;
                else terms[k].second |= Bits{1} << i;
            }
        }
        for (auto value : entries) require(value == 1);
        require(index >= 0);
        std::swap(terms[position], terms[2]);
        tests[index].push_back({terms[0],terms[1],terms[2],exponent});
    }
    if (has_avoiding_assignment(0,0,0)) {
        std::cerr << "An avoiding assignment exists.\n";
        return 1;
    }
    std::cout << "Certified " << m << " triples on " << n << " primes mod 3. "
              << visited << " partial assignments visited.\n";
}
