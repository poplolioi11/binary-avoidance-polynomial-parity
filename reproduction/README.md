# Reproducing the finite length checks

Run the following commands from the repository root. They use Python 3.9 or later and the standard library. The exhaustive run also needs a C++ compiler with C++20 support.

```sh
python3 -B reproduction/verify.py
python3 -B reproduction/verify.py --scan
```

The first command checks both rational generating functions against independent signed prefix automata, then checks the exact recurrence identities in integer polynomial arithmetic. It also counts the actual words through lengths 15 and 16 for the quadratic and cubic examples, verifies the finite-field root representatives, and checks the archived candidate arithmetic. The last message in this mode describes the stored search receipts.

The second command regenerates the searches from source in a temporary directory. Use `--cxx clang++` or `--cxx g++` to select a compiler.

| Search | Maximum permitted pattern length | Irredundant pattern sets | Screening outcome |
| --- | ---: | ---: | --- |
| Two patterns | 8 | 120,225 | 30,687 representatives under complement and reversal. Four modular candidates. Exact rational arithmetic eliminates all four. |
| Three patterns | 9 | 157,425,880 | Every set is tested at 1 and at the 11 relevant finite-field orders. All tests eliminate all candidates. Complement covers the root at −1. |

Here an irredundant set has distinct nonempty patterns, with no pattern a contiguous subword of another. The scanners store polynomials as coefficient lists in ascending exponent order.

## Receipt columns

- `pairs-through-8.tsv` has a header giving its four fields. The matching output `pair-candidates-through-8.tsv` records each pattern pair followed by the numerator and raw denominator.
- `triples-z1-*.tsv` records the longest pattern length, the number of sets, and the count surviving each successive zero coefficient in the Taylor expansion at 1.
- `triples-modular-*.tsv` prepends the root order to the same fields. For these receipts the Taylor coefficients are checked in the field of 2521 elements.

The finite searches certify the length lower bounds. The Lean sources separately prove the all-length recurrence identities for the two concrete examples.
