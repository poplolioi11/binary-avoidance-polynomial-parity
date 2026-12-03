"""Build all Lean sources in a temporary directory and check the main theorems."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
from subprocess import run
from tempfile import TemporaryDirectory


MODULES = (
    "FirstOccurrence",
    "WeightedWords",
    "QuadraticRecurrence",
    "QuadraticLanguage",
    "QuadraticAvoidance",
    "CubicRecurrence",
    "CubicLanguage",
    "CubicAvoidance",
    "CubicStepFormula",
)

ENDPOINTS = (
    "ParityWord.mem_binaryWords",
    "ParityWord.distinct_binaryWords",
    "TwoForbiddenQuadratic.validFront_reverse",
    "TwoForbiddenQuadratic.runFront_semantics",
    "TwoForbiddenQuadratic.avoidanceImbalance_eq_count_difference",
    "TwoForbiddenQuadratic.count_difference_add_thirty",
    "TwoForbiddenQuadratic.count_difference_steps",
    "TwoForbiddenQuadratic.count_difference_multiples_of_thirty",
    "ThreeForbiddenCubic.runFront_semantics",
    "ThreeForbiddenCubic.count_difference_recurrence",
    "ThreeForbiddenCubic.count_difference_add_210",
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def build(lean):
    if Path(lean).parent != Path(".") or lean.startswith("./"):
        lean = os.path.abspath(lean)
    source_root = Path(__file__).resolve().parent
    strict = [lean, "--trust=0", "-DwarningAsError=true"]
    version = run([lean, "--version"], text=True, capture_output=True,
                  cwd=source_root, check=True).stdout
    print(version, end="", flush=True)
    if "version 4.8.0," not in version:
        raise ValueError("These sources target Lean 4.8.0.")

    with TemporaryDirectory(prefix="parity-growth-lean-") as temporary:
        env = {**os.environ, "LEAN_PATH": temporary}
        for module in MODULES:
            source = source_root / f"{module}.lean"
            compiled = Path(temporary) / f"{module}.olean"
            run([*strict, "-o", str(compiled), source.name], cwd=source_root, env=env,
                check=True)
            print(f"PASS {source.name} sha256={sha256(source.read_bytes()).hexdigest()}",
                  flush=True)

        audit = "import QuadraticAvoidance\nimport CubicStepFormula\n"
        audit += "\n".join(f"#print axioms {endpoint}" for endpoint in ENDPOINTS) + "\n"
        result = run([*strict, "--stdin"], input=audit, text=True, capture_output=True,
                     cwd=source_root, env=env)
        print(result.stdout + result.stderr, end="")
        result.check_returncode()
        for endpoint in ENDPOINTS:
            match = re.search(rf"'{re.escape(endpoint)}' depends on axioms:\s*\[([^\]]*)\]",
                              result.stdout)
            if match is None:
                raise ValueError(f"Missing axiom report for {endpoint}.")
            axioms = {name.strip() for name in match.group(1).split(",") if name.strip()}
            if axioms - STANDARD_AXIOMS:
                raise ValueError(f"Unexpected axioms for {endpoint}: {sorted(axioms)}")
        print("PASS all main theorems use only the listed standard Lean axioms")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.8.0 executable")
    build(parser.parse_args().lean)
