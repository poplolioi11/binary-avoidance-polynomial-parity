# Quadratic and cubic parity imbalance in binary factor avoidance

For a set \(F\) of forbidden contiguous binary factors, let \(a_n(F)\) be the number of length-\(n\) avoiding words with an even number of ones minus the number with an odd number of ones.

| Forbidden factors | Leading term of \(a_n(F)\) | Exact recurrence for every \(n\ge0\) |
| --- | --- | --- |
| `010`, `000001100` | \(n^2/60\) | \(a_{n+30}-a_n=n+16\) |
| `010`, `0000000001`, `0001101100` | \(n^3/1260\) | \(a_{n+210}-a_n=n(n+223)/2+8036\) |

Within sets of the indicated size whose members are pairwise factor-incomparable, the smallest possible longest forbidden word has length 9 in the quadratic case and 10 in the cubic case. The length bounds follow from exhaustive exact computations. Whether two binary forbidden factors can produce cubic imbalance remains unresolved here.

At length three, both examples remove only `010`. That word has one `1`, so removing it changes the even-minus-odd count from zero to one. At longer lengths an automaton keeps track of the suffix that could begin a forbidden word. Each allowed transition on `0` keeps the sign, while a transition on `1` reverses it. This makes it possible to count the difference using integer additions and subtractions.

## Manuscript

The [English manuscript](manuscript/polynomial-parity.pdf) contains the signed overlap calculation, exact formulas, and the minimum-length proof with its finite-search component. The [LaTeX source](manuscript/polynomial-parity.tex) builds with `tectonic manuscript/polynomial-parity.tex`. The [versioned release](https://github.com/poplolioi11/binary-avoidance-polynomial-parity/releases/tag/v1.0.0) fixes the version for citation. [Citation metadata](CITATION.cff)

## Reproduce

Use Python 3.9 or later and Lean 4.8.0. The Lean proof uses the core toolchain. Pass `--lean /path/to/lean` to select a separate compiler binary. The full exact search also requires a compiler with C++20 support. [Lean 4.8.0](https://github.com/leanprover/lean4/releases/tag/v4.8.0)

```sh
python3 -B lean/verify.py
python3 -B reproduction/verify.py
python3 -B reproduction/verify.py --scan
```

The first command rebuilds the proofs from source and reports their kernel axiom dependencies. It covers both all-length recurrences starting from the two actual parity counts for each example. The second command verifies the explicit examples and finite certificate data. The third reproduces the complete minimum-length enumeration. The manuscript derives the generating functions and explains why the finite computations suffice.

## Prior work and AI use

The parity statistic and the overlap method follow the works cited in the manuscript. This release makes no priority claim. Chen-Yu Chu initiated the research direction, requested formal verification, and authorized publication. The [AI use statement](AI-USE.md) records how Codex and its agents contributed and what was checked.
