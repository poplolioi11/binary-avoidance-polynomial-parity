# Checking the Lean sources

Run from the repository root using Lean 4.8.0 and Python 3.9 or later. The checkout includes a `lean-toolchain` file for Elan users. The proofs use Lean's standard libraries.

```sh
python3 -B lean/verify.py
python3 -B lean/verify.py --lean /path/to/lean
```

The commands are equivalent when the default `lean` on your path is version 4.8.0. The verifier builds all nine modules in a fresh temporary directory, prints their SHA-256 hashes, and audits the main theorem axioms. It accepts only `propext`, `Classical.choice`, and `Quot.sound` in those reports.

The main statements count actual binary words. The word lists enumerate each binary word exactly once, and the parity definitions classify each word by the number of ones. The automaton proofs connect the finite-state recurrences to those word counts.

| Result | Main theorem |
| --- | --- |
| Quadratic example, (A_{n+30}=A_n+n+16) | [`TwoForbiddenQuadratic.count_difference_add_thirty`](QuadraticAvoidance.lean) |
| Quadratic example, (A_{30k}=15k^2+k+1) | [`TwoForbiddenQuadratic.count_difference_multiples_of_thirty`](QuadraticAvoidance.lean) |
| Cubic example, (2(A_{n+210}-A_n)=n(n+223)+16072) | [`ThreeForbiddenCubic.count_difference_add_210`](CubicStepFormula.lean) |

The argument that these identities imply the asymptotic degrees appears in the paper. The [finite-search code](../reproduction/README.md) supplies the separate minimum-length certificates.
