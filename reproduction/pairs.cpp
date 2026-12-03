#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int max_word_length = 24;
constexpr int max_degree = 2 * max_word_length;
constexpr int prime = 101;

struct Polynomial {
  std::array<int, max_degree + 1> coefficients{};
  int degree = 0;

  void trim() {
    while (degree > 0 && coefficients[degree] == 0) {
      --degree;
    }
  }

  bool is_zero() const { return degree == 0 && coefficients[0] == 0; }
};

struct Word {
  int length;
  unsigned bits;
  unsigned mask;
  unsigned id;
  unsigned reversed_id;
  std::array<int, max_word_length + 1> suffix_sign{};
  Polynomial diagonal;
};

unsigned mask_for(int length) { return (1u << length) - 1u; }

int sign(unsigned bits) { return std::popcount(bits) % 2 == 0 ? 1 : -1; }

Polynomial correlation(const Word& first, const Word& second) {
  Polynomial result;
  for (int overlap = 1; overlap <= std::min(first.length, second.length); ++overlap) {
    if ((first.bits & mask_for(overlap)) == (second.bits >> (second.length - overlap))) {
      int appended = second.length - overlap;
      result.coefficients[appended] = second.suffix_sign[appended];
      result.degree = std::max(result.degree, appended);
    }
  }
  return result;
}

Word make_word(int length, unsigned bits) {
  unsigned mask = mask_for(length);
  unsigned reversed = 0;
  unsigned leftover = bits;
  for (int i = 0; i < length; ++i) {
    reversed = (reversed << 1) | (leftover & 1u);
    leftover >>= 1;
  }
  Word word{length, bits, mask, mask + 1 + bits, mask + 1 + reversed, {}, {}};
  for (int length = 0; length <= word.length; ++length) {
    word.suffix_sign[length] = sign(bits & mask_for(length));
  }
  word.diagonal = correlation(word, word);
  return word;
}

bool contains(const Word& tail, const Word& head) {
  for (int shift = 0; shift <= tail.length - head.length; ++shift) {
    if (((tail.bits >> shift) & head.mask) == head.bits) {
      return true;
    }
  }
  return false;
}

auto pair_key(unsigned first, unsigned second) {
  return std::pair{std::min(first, second), std::max(first, second)};
}

bool canonical(const Word& first, const Word& second) {
  auto original = pair_key(first.id, second.id);
  auto complemented = pair_key(first.id ^ first.mask, second.id ^ second.mask);
  auto reversed = pair_key(first.reversed_id, second.reversed_id);
  auto reversed_complemented = pair_key(first.reversed_id ^ first.mask, second.reversed_id ^ second.mask);
  return original <= complemented && original <= reversed && original <= reversed_complemented;
}

void add_product(Polynomial& target, const Polynomial& left, const Polynomial& right, int factor) {
  target.degree = std::max(target.degree, left.degree + right.degree);
  for (int i = 0; i <= left.degree; ++i) {
    if (left.coefficients[i] == 0) {
      continue;
    }
    for (int j = 0; j <= right.degree; ++j) {
      target.coefficients[i + j] += factor * left.coefficients[i] * right.coefficients[j];
    }
  }
}

void add_difference_shifted(Polynomial& target, const Polynomial& first,
                            const Polynomial& second, int shift, int factor) {
  int degree = std::max(first.degree, second.degree);
  target.degree = std::max(target.degree, degree + shift);
  for (int i = 0; i <= degree; ++i) {
    target.coefficients[i + shift] += factor * (first.coefficients[i] - second.coefficients[i]);
  }
}

std::pair<Polynomial, Polynomial> fraction(const Word& x, const Word& y) {
  auto xy = correlation(x, y);
  auto yx = correlation(y, x);
  Polynomial numerator;
  add_product(numerator, x.diagonal, y.diagonal, 1);
  add_product(numerator, xy, yx, -1);
  numerator.trim();
  Polynomial denominator = numerator;
  add_difference_shifted(denominator, y.diagonal, xy, x.length, x.suffix_sign[x.length]);
  add_difference_shifted(denominator, x.diagonal, yx, y.length, y.suffix_sign[y.length]);
  denominator.trim();
  return {numerator, denominator};
}

int residue(int number) {
  int value = number % prime;
  return value < 0 ? value + prime : value;
}

std::array<int, prime> inverses() {
  std::array<int, prime> result{};
  for (int a = 1; a < prime; ++a) {
    for (int b = 1; b < prime; ++b) {
      if ((a * b) % prime == 1) {
        result[a] = b;
        break;
      }
    }
  }
  return result;
}

Polynomial derivative(const Polynomial& source) {
  Polynomial result;
  result.degree = std::max(0, source.degree - 1);
  for (int i = 1; i <= source.degree; ++i) {
    result.coefficients[i - 1] = residue(i * source.coefficients[i]);
  }
  result.trim();
  return result;
}

Polynomial gcd(Polynomial left, Polynomial right, const std::array<int, prime>& inverse) {
  while (!right.is_zero() && right.degree > 0) {
    int leading_inverse = inverse[right.coefficients[right.degree]];
    while (!left.is_zero() && left.degree >= right.degree) {
      int amount = (left.coefficients[left.degree] * leading_inverse) % prime;
      int offset = left.degree - right.degree;
      for (int i = 0; i < right.degree; ++i) {
        left.coefficients[i + offset] = residue(left.coefficients[i + offset] - amount * right.coefficients[i]);
      }
      left.coefficients[left.degree] = 0;
      left.trim();
    }
    std::swap(left, right);
  }
  return right.is_zero() ? left : right;
}

bool can_have_multiple_root(Polynomial denominator, int multiplicity,
                            const std::array<int, prime>& inverse) {
  if (denominator.degree < multiplicity) {
    return false;
  }
  if (residue(denominator.coefficients[denominator.degree]) == 0) {
    // Never exclude a case when reduction could lower the degree.
    return true;
  }
  for (int i = 0; i <= denominator.degree; ++i) {
    denominator.coefficients[i] = residue(denominator.coefficients[i]);
  }
  Polynomial shared = denominator;
  for (int order = 1; order < multiplicity; ++order) {
    denominator = derivative(denominator);
    shared = gcd(shared, denominator, inverse);
    if (shared.degree < multiplicity - order) {
      return false;
    }
  }
  return true;
}

std::string text(const Word& word) {
  std::string result(word.length, '0');
  for (int i = 0; i < word.length; ++i) {
    if ((word.bits & (1u << i)) != 0) {
      result[word.length - 1 - i] = '1';
    }
  }
  return result;
}

void print_polynomial(const Polynomial& poly) {
  for (int i = 0; i <= poly.degree; ++i) {
    if (i > 0) {
      std::cout << ',';
    }
    std::cout << poly.coefficients[i];
  }
}

bool screening_self_test() {
  auto inverse = inverses();
  Polynomial triple{{1, -3, 3, -1}, 3};
  Polynomial quadruple{{1, -4, 6, -4, 1}, 4};
  Polynomial simple{{1, 0, 0, 0, 1}, 4};
  Polynomial degree_drop{{1, 0, 0, 0, prime}, 4};
  return can_have_multiple_root(triple, 3, inverse) &&
         !can_have_multiple_root(triple, 4, inverse) &&
         can_have_multiple_root(quadruple, 4, inverse) &&
         !can_have_multiple_root(simple, 2, inverse) &&
         can_have_multiple_root(degree_drop, 4, inverse);
}
}  // namespace

int main(int argc, char** argv) {
  if (!screening_self_test()) {
    std::cerr << "Modular multiple-root filter failed its self-check.\n";
    return 1;
  }
  if (argc == 2 && std::string(argv[1]) == "--self-test") {
    std::cout << "PASS synthetic polynomial multiple-root tests\n";
    return 0;
  }
  int last = argc > 1 ? std::atoi(argv[1]) : 8;
  int first = argc > 2 ? std::atoi(argv[2]) : 1;
  int short_cap = argc > 3 ? std::atoi(argv[3]) : last;
  int multiplicity = argc > 4 ? std::atoi(argv[4]) : 3;
  if (first < 1 || last < first || last > max_word_length || short_cap < 1 ||
      short_cap > last || multiplicity < 2 || multiplicity > max_degree) {
    std::cerr << "Usage: scan MAX_LENGTH [MINIMUM_MAX_LENGTH [SHORT_WORD_CAP [ROOT_MULTIPLICITY]]]\n";
    return 2;
  }
  auto inverse = inverses();
  std::vector<Word> words;
  for (int length = 1; length <= short_cap; ++length) {
    for (unsigned bits = 0; bits <= mask_for(length); ++bits) {
      words.push_back(make_word(length, bits));
    }
  }

  std::array<std::uint64_t, max_word_length + 1> irredundant{};
  std::array<std::uint64_t, max_word_length + 1> representatives{};
  std::array<std::uint64_t, max_word_length + 1> candidates{};
  for (int length = first; length <= last; ++length) {
    for (unsigned bits = 0; bits <= mask_for(length); ++bits) {
      Word y = make_word(length, bits);
      for (const auto& x : words) {
        if (x.id >= y.id) {
          break;
        }
        if (contains(y, x)) {
          continue;
        }
        ++irredundant[y.length];
        if (!canonical(x, y)) {
          continue;
        }
        ++representatives[y.length];
        auto [numerator, denominator] = fraction(x, y);
        if (!can_have_multiple_root(denominator, multiplicity, inverse)) {
          continue;
        }
        ++candidates[y.length];
        std::cout << text(x) << '\t' << text(y) << '\t';
        print_polynomial(numerator);
        std::cout << '\t';
        print_polynomial(denominator);
        std::cout << '\n';
      }
    }
    std::cerr << "completed max_length " << length << ": " << irredundant[length]
              << " pairs, " << representatives[length] << " representatives, " << candidates[length]
              << " modular candidates\n";
  }

  std::cerr << "max_length\tirredundant\trepresentatives\tmodular_candidates\n";
  for (int length = first; length <= last; ++length) {
    std::cerr << length << '\t' << irredundant[length] << '\t' << representatives[length]
              << '\t' << candidates[length] << '\n';
  }
}
