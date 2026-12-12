#!/usr/bin/env python3
"""QA controls for the Erdős 652 package.

Positive controls: Challenge.lean and Solution.lean carry the identical
`distinctDistancesFrom` definition body and the identical theorem
signature for erdos_652.variants.first; Solution.lean has no sorry /
native_decide / extra axiom declarations.
Negative (falsifier) controls: the checker must reject a mutated
conclusion (= 1 becomes = 2), a mutated boundary hypothesis
(2 ≤ n becomes 1 ≤ n — the n = 2 boundary case, center plus one
point, is the smallest legal input; n = 1 would give 0 distances),
a mutated definition body, and an injected sorry — verified by
self-test below, so a checker that cannot fail is not shipped.
Boundary control: the exact statement requires 2 ≤ n and concludes
distinctDistancesFrom points point = 1.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

DEFS = ["distinctDistancesFrom"]
THEOREM_SIG = (
    "theorem erdos_652.variants.first (n : ℕ) (hn : 2 ≤ n) : "
    "∃ points : Finset ℝ², points.card = n ∧ "
    "∃ point ∈ points, distinctDistancesFrom points point = 1"
)


def extract(text: str, name: str) -> str:
    """Return the normalized definition block for `name`."""
    pat = re.compile(
        r"^(?:noncomputable\s+)?def\s+" + re.escape(name) + r"\b.*?(?=^\S|\Z)",
        re.M | re.S,
    )
    m = pat.search(text)
    if not m:
        raise SystemExit(f"FAIL: definition {name} not found")
    return re.sub(r"\s+", " ", m.group(0)).strip()


def normalize(text: str) -> str:
    return re.sub(r"\s+", " ", text)


def check(challenge: str, solution: str) -> list[str]:
    errors = []
    for name in DEFS:
        if extract(challenge, name) != extract(solution, name):
            errors.append(f"definition {name} differs Challenge vs Solution")
    for label, text in [("Challenge", challenge), ("Solution", solution)]:
        if THEOREM_SIG not in normalize(text):
            errors.append(f"{label}: exact signature '{THEOREM_SIG}' missing")
    code = re.sub(r"/-.*?-/", "", solution, flags=re.S)
    code = re.sub(r"--.*", "", code)
    for bad in ["sorry", "native_decide", "axiom "]:
        if bad in code:
            errors.append(f"Solution: forbidden token '{bad}' present")
    return errors


def main() -> int:
    challenge = (ROOT / "Challenge.lean").read_text()
    solution = (ROOT / "Solution.lean").read_text()

    errors = check(challenge, solution)
    if errors:
        for e in errors:
            print("FAIL:", e)
        return 1
    print("OK: definition + signature match; no sorry/native_decide/axiom")

    # Falsifier controls: mutations must be rejected. Each mutation is
    # asserted to actually change the text, so a stale needle cannot
    # silently turn a falsifier into a no-op (also under `python3 -O`).
    mutations = [
        ("mutated conclusion =2",
         solution.replace("distinctDistancesFrom points point = 1",
                          "distinctDistancesFrom points point = 2")),
        ("mutated boundary 1 ≤ n",
         solution.replace("(hn : 2 ≤ n)", "(hn : 1 ≤ n)")),
        ("mutated definition body",
         solution.replace("dist x pt", "dist pt x")),
        ("injected sorry",
         solution + "\ntheorem bogus : True := by sorry\n"),
    ]
    for label, mut in mutations:
        if mut == solution:
            print(f"FAIL: falsifier control '{label}' did not mutate the text")
            return 1
        if not check(challenge, mut):
            print(f"FAIL: falsifier control — {label} accepted")
            return 1
    print("OK: falsifier controls reject =2 / 1 ≤ n / mutated def / sorry")
    return 0


if __name__ == "__main__":
    sys.exit(main())
