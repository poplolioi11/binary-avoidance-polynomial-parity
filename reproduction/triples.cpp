#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Jet = std::array<std::int64_t, 4>;
using Row = std::array<std::int64_t, 3>;

struct Word {
    std::string text;
    int value;
    int length;
};

struct Pair {
    bool contains;
    Jet taylor;
};

std::int64_t determinant(const Row &a, const Row &b, const Row &c) {
    return a[0] * (b[1] * c[2] - b[2] * c[1])
         - a[1] * (b[0] * c[2] - b[2] * c[0])
         + a[2] * (b[0] * c[1] - b[1] * c[0]);
}

int binomial(int n, int k) {
    if (k > n) return 0;
    int result = 1;
    for (int j = 0; j < k; ++j) result = result * (n - j) / (j + 1);
    return result;
}

int modular_power(int x, int exponent, int prime) {
    int value = 1;
    while (exponent--) value = value * x % prime;
    return value;
}

int main(int argc, char **argv) {
    if (argc < 2 || argc > 4) throw std::invalid_argument("usage: scan MAX_LENGTH [MIN_MAX_LENGTH [ORDER]]");
    const int maximum = std::stoi(argv[1]);
    const int minimum = argc >= 3 ? std::stoi(argv[2]) : 1;
    const int order = argc == 4 ? std::stoi(argv[3]) : 1;
    if (maximum < 1 || maximum > 10 || minimum < 1 || minimum > maximum)
        throw std::invalid_argument("require 1 <= MIN_MAX_LENGTH <= MAX_LENGTH <= 10");
    constexpr int prime = 2521;
    if (order < 1 || (prime - 1) % order)
        throw std::invalid_argument("ORDER must divide 2520");
    const int root = modular_power(17, (prime - 1) / order, prime);
    int taylor[11][4] = {};
    for (int degree = 0; degree <= maximum; ++degree)
        for (int k = 0; k < 4 && k <= degree; ++k)
            taylor[degree][k] = binomial(degree, k) *
                (order == 1 ? 1 : modular_power(root, degree - k, prime));

    std::vector<Word> words;
    for (int length = 1; length <= maximum; ++length) {
        for (int value = 0; value < 1 << length; ++value) {
            std::string name(length, '0');
            for (int i = 0; i < length; ++i)
                name[length-1-i] = '0' + ((value >> i) & 1);
            words.push_back({name, value, length});
        }
    }
    const int size = static_cast<int>(words.size());
    std::vector<Pair> pairs(size * size);
    for (int i = 0; i < size; ++i) {
        auto &a = words[i];
        for (int j = 0; j < size; ++j) {
            auto &b = words[j];
            auto &pair = pairs[i * size + j];
            pair.contains = a.text.find(b.text) != std::string::npos
                         || b.text.find(a.text) != std::string::npos;
            const int sign_b = (__builtin_popcount(b.value) & 1) ? -1 : 1;
            for (int k = 0; k < 4; ++k) pair.taylor[k] = sign_b * taylor[b.length][k];
            for (int overlap = 1; overlap <= std::min(a.length, b.length); ++overlap) {
                if ((a.value & ((1 << overlap) - 1)) != (b.value >> (b.length - overlap)))
                    continue;
                const int length = b.length - overlap;
                const int suffix = b.value & ((1 << length) - 1);
                const int sign = (__builtin_popcount(suffix) & 1) ? -1 : 1;
                for (int k = 0; k < 4; ++k) pair.taylor[k] += sign * taylor[length][k];
            }
            if (order != 1)
                for (auto &coefficient : pair.taylor) coefficient %= prime;
        }
    }

    std::vector<std::array<std::int64_t, 5>> counts(maximum + 1);
    for (int i = 0; i < size; ++i) {
        const Pair *a = &pairs[i * size];
        for (int j = i + 1; j < size; ++j) {
            if (a[j].contains) continue;
            const Pair *b = &pairs[j * size];
            for (int k = std::max(j + 1, (1 << minimum) - 2); k < size; ++k) {
                if (a[k].contains || b[k].contains) continue;
                const Pair *c = &pairs[k * size];
                auto &count = counts[words[k].length];
                ++count[0];
                Row ra[4], rb[4], rc[4];
                for (int degree = 0; degree < 4; ++degree) {
                    ra[degree] = {a[i].taylor[degree], a[j].taylor[degree], a[k].taylor[degree]};
                    rb[degree] = {b[i].taylor[degree], b[j].taylor[degree], b[k].taylor[degree]};
                    rc[degree] = {c[i].taylor[degree], c[j].taylor[degree], c[k].taylor[degree]};
                }
                int degree = 0;
                for (; degree < 4; ++degree) {
                    std::int64_t coefficient = 0;
                    for (int p = 0; p <= degree; ++p)
                        for (int q = 0; q <= degree - p; ++q)
                            coefficient += determinant(ra[p], rb[q], rc[degree - p - q]);
                    if (order == 1 ? coefficient != 0 : coefficient % prime != 0) break;
                    ++count[degree + 1];
                }
                if (degree == 4)
                    std::cout << words[i].text << '\t' << words[j].text << '\t' << words[k].text << '\n';
            }
        }
    }
    for (int length = minimum; length <= maximum; ++length) {
        std::cerr << length;
        for (auto count : counts[length]) std::cerr << '\t' << count;
        std::cerr << '\n';
    }
}
