"""Check the examples exactly and optionally rerun both minimum-length searches."""

import argparse
from itertools import islice, product
from math import gcd, isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from polynomials import (binomial, certify_fraction, mul, polynomial_gcd,
                         signed_prefix_automaton, sub)
from triple_fraction import fraction as triple_fraction


HERE = Path(__file__).resolve().parent
RECEIPTS = HERE / "receipts"
PAIR_WORDS = ("010", "000001100")
PAIR_NUMERATOR = [1, 0, -1, 0, 0, 0, 0, 1, 1, -1]
TRIPLE_WORDS = ("010", "0000000001", "0001101100")
TRIPLE_NUMERATOR = [1, 0, -1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 1]
ORDERS = (3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 18)


def denominator(*exponents):
    result = [1]
    for degree in exponents:
        result = mul(result, binomial(degree))
    return result


def cross_check(words, numerator, den, term_count, brute_max):
    certify_fraction(words, numerator, den)
    assert polynomial_gcd(numerator, den) == [1]
    assert sum(numerator) == 1
    terms = list(islice(signed_prefix_automaton(words), term_count))
    for length in range(brute_max + 1):
        direct = 0
        for bits in product("01", repeat=length):
            word = "".join(bits)
            if all(forbidden not in word for forbidden in words):
                direct += (-1) ** word.count("1")
        assert direct == terms[length], (words, length, direct, terms[length])
    return terms


def verify_examples():
    pair_den = denominator(2, 3, 5)
    pair_terms = cross_check(PAIR_WORDS, PAIR_NUMERATOR, pair_den, 151, 15)
    shifted = sub(mul(binomial(30), PAIR_NUMERATOR), mul(pair_den, pair_terms[:30]))
    assert mul(denominator(1, 1), shifted) == [0] * 30 + mul([16, -15], pair_den)
    assert all(pair_terms[n + 30] == pair_terms[n] + n + 16 for n in range(121))
    print("PASS quadratic fraction and 30-step recurrence; direct word counts through length 15")

    triple_den = denominator(2, 3, 5, 7)
    assert triple_fraction(TRIPLE_WORDS) == (TRIPLE_NUMERATOR, triple_den)
    triple_terms = cross_check(TRIPLE_WORDS, TRIPLE_NUMERATOR, triple_den, 421, 16)
    shifted = sub(mul(binomial(210), TRIPLE_NUMERATOR), mul(triple_den, triple_terms[:210]))
    assert mul(denominator(1, 1, 1), shifted) == [0] * 210 + mul([8036, -15960, 7925], triple_den)
    assert all(2 * (triple_terms[n + 210] - triple_terms[n]) == n * (n + 223) + 16072
               for n in range(211))
    print("PASS cubic fraction and 210-step recurrence; direct word counts through length 16")


def derivative(poly):
    return [i * coefficient for i, coefficient in enumerate(poly) if i > 0] or [0]


def check_pair_candidates(candidate_text):
    lines = candidate_text.splitlines()
    assert len(lines) == 4
    seen = set()
    for line in lines:
        first, second, num, den = line.split("\t")
        words = (first, second)
        assert words not in seen and max(map(len, words)) <= 8
        seen.add(words)
        numerator = list(map(int, num.split(",")))
        denominator_coefficients = list(map(int, den.split(",")))
        certify_fraction(words, numerator, denominator_coefficients)
        first_derivative = derivative(denominator_coefficients)
        common = polynomial_gcd(denominator_coefficients, first_derivative)
        assert polynomial_gcd(common, derivative(first_derivative)) == [1], words
    print("PASS all four pair candidates have exact gcd(D, D', D'') = 1")


def verify_roots_of_unity():
    prime, generator = 2521, 17
    assert all(prime % divisor for divisor in range(2, isqrt(prime) + 1))
    assert prime - 1 == 2**3 * 3**2 * 5 * 7
    assert all(pow(generator, (prime - 1) // divisor, prime) != 1
               for divisor in (2, 3, 5, 7))
    # A cyclotomic factor to the fourth power in degree at most 27 needs
    # phi(order) <= 6. The bound phi(order)^2 >= order/2 cuts off at 72.
    assert tuple(order for order in range(1, 73)
                 if sum(gcd(j, order) == 1 for j in range(1, order + 1)) <= 6) == (1, 2, *ORDERS)
    for order in ORDERS:
        root = pow(generator, (prime - 1) // order, prime)
        assert pow(root, order, prime) == 1
        assert all(pow(root, i, prime) != 1 for i in range(1, order))
    print("PASS complete roots-of-unity test list and finite-field representatives")


def read_receipt(name):
    return (RECEIPTS / name).read_text()


def integer_rows(text):
    return [tuple(map(int, line.split())) for line in text.splitlines()]


def verify_receipts():
    pair_header, *pair_lines = read_receipt("pairs-through-8.tsv").splitlines()
    assert pair_header == "max_length\tirredundant\trepresentatives\tmodular_candidates"
    pair_rows = integer_rows("\n".join(pair_lines))
    assert [row[0] for row in pair_rows] == list(range(1, 9))
    assert sum(row[1] for row in pair_rows) == 120_225
    assert sum(row[2] for row in pair_rows) == 30_687
    assert [row[-1] for row in pair_rows] == [0] * 7 + [4]
    check_pair_candidates(read_receipt("pair-candidates-through-8.tsv"))

    triple_rows = integer_rows(read_receipt("triples-z1-through-8.tsv")
                               + read_receipt("triples-z1-length-9.tsv"))
    assert [row[0] for row in triple_rows] == list(range(1, 10))
    by_length = {row[0]: row[1] for row in triple_rows}
    assert sum(by_length.values()) == 157_425_880
    assert all(row[-1] == 0 for row in triple_rows)
    for receipt, lengths in (("triples-modular-through-8.tsv", range(1, 9)),
                             ("triples-modular-length-9.tsv", (9,))):
        rows = integer_rows(read_receipt(receipt))
        assert [(row[0], row[1]) for row in rows] == list(product(ORDERS, lengths))
        assert all(row[2] == by_length[row[1]] and row[-1] == 0 for row in rows)
    print("PASS archived search counts; use --scan to regenerate the finite searches")


def compile_scanner(cxx, standard, source, directory):
    binary = Path(directory) / Path(source).stem
    run([cxx, f"-std={standard}", "-O3", "-Wall", "-Wextra", "-Werror",
         str(HERE / source), "-o", str(binary)], check=True)
    return binary


def rerun_scans(cxx):
    with TemporaryDirectory(prefix="parity-growth-scan-") as temporary:
        pairs = compile_scanner(cxx, "c++20", "pairs.cpp", temporary)
        run([pairs, "--self-test"], check=True)
        scan = run([pairs, "8"], capture_output=True, text=True, check=True)
        header = "max_length\tirredundant\trepresentatives\tmodular_candidates\n"
        assert header + scan.stderr.split(header, 1)[1] == read_receipt("pairs-through-8.tsv")
        assert scan.stdout == read_receipt("pair-candidates-through-8.tsv")
        print("PASS regenerated pair search through maximum length 8", flush=True)

        triples = compile_scanner(cxx, "c++17", "triples.cpp", temporary)
        for maximum, minimum, label in ((8, 1, "through-8"), (9, 9, "length-9")):
            exact = run([triples, str(maximum), str(minimum)], capture_output=True,
                        text=True, check=True)
            assert not exact.stdout
            assert exact.stderr == read_receipt(f"triples-z1-{label}.tsv")
            rows = []
            for order in ORDERS:
                scan = run([triples, str(maximum), str(minimum), str(order)],
                           capture_output=True, text=True, check=True)
                assert not scan.stdout, (maximum, order, scan.stdout)
                rows.extend(f"{order}\t{line}\n" for line in scan.stderr.splitlines())
                print(f"PASS regenerated triple search {label} at root order {order}", flush=True)
            assert "".join(rows) == read_receipt(f"triples-modular-{label}.tsv")
        print("PASS regenerated triple search through maximum length 9")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", action="store_true", help="regenerate both finite searches")
    parser.add_argument("--cxx", default="c++", help="C++ compiler for --scan")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("The verifier requires assertions. Run Python without -O.")
    verify_examples()
    verify_roots_of_unity()
    verify_receipts()
    if args.scan:
        rerun_scans(args.cxx)
