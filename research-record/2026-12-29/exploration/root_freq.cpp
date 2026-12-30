// Verify a weighted cover of all completely multiplicative sign assignments.
// Each input row gives x,y,z,w with x^2+y^2=2z^2, x<z<y and weight w.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using Bits = std::uint64_t;
using Int = std::int64_t;

void require(bool ok) {
    if (!ok) throw std::runtime_error("Invalid sign certificate");
}

bool prime(int n) {
    if (n < 2) return false;
    for (int i = 2; i <= n/i; ++i) if (n%i == 0) return false;
    return true;
}

std::vector<int> primes;

Bits parity_vector(Int v) {
    Bits result = 0;
    for (unsigned j = 0; j < primes.size(); ++j) {
        while (v % primes[j] == 0) {
            v /= primes[j];
            result ^= Bits(1) << j;
        }
    }
    Int s = std::llround(std::sqrt(double(v)));
    require(s*s == v); // remaining prime exponents are all even
    return result;
}

struct Test {
    Bits a, b;
    int weight;
};

std::vector<std::vector<Test>> tests;
std::uint64_t nodes = 0;
int target;

// 'bits' records the primes already given sign -1.
// 'value' counts the weight proved monochromatic so far.
void check(unsigned i, Bits bits, int value) {
    ++nodes;
    require(i < tests.size());
    int scores[2] = {value,value};
    for (const Test &e : tests[i]) {
        if (!__builtin_parityll(bits & e.b)) {
            scores[__builtin_parityll(bits & e.a)] += e.weight;
            if (std::min(scores[0], scores[1]) >= target) return;
        }
    }
    if (scores[0] < target) check(i+1,bits,scores[0]);
    if (scores[1] < target) check(i+1,bits | (Bits(1)<<i),scores[1]);
}

int main() {
    int n = 0, m = 0;
    std::cin >> n >> m;
    require(n == 38 && m == 262);
    primes.resize(n);
    for (int &p : primes) {
        std::cin >> p;
        require(prime(p));
    }
    require(std::set<int>(primes.begin(),primes.end()).size() == primes.size());
    tests.resize(n);
    int total = 0;
    for (int i = 0; i < m; ++i) {
        Int x = 0, y = 0, z = 0;
        int w = 0;
        std::cin >> x >> y >> z >> w;
        require(0 < x && x < z && z < y && y < 1500000000);
        require(x*x + y*y == 2*z*z && 0 < w && w <= 10000);
        total += w;
        Bits c = parity_vector(z);
        Bits a = parity_vector(x) ^ c;
        Bits b = parity_vector(y) ^ c;
        if (a < b) std::swap(a,b);
        require(a != 0);
        unsigned j = 0;
        for (Bits t = a; t > 1; t >>= 1) ++j;
        if (b >> j) b ^= a;
        tests[j].push_back({a,b,w});
    }
    target = (total+9)/10;
    check(0,0,0);
    std::cout << "Certified sign weight at least " << target << "/" << total
              << " at " << nodes << " search nodes.\n";
}

