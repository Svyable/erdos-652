# Erdős Problem 652, variant `first`: $R(x_1) = 1$ is possible

**Label: unconditional classical formalization of a trivial variant,
proved from first principles — not new mathematics, not a novel
resolution, not conditional, not a reduction.** Registry-formalization
row only.

For every $n \ge 2$ there is a set of $n$ points in the plane with a
point determining exactly one distinct distance to the other points
(statement, `ℝ²` notation, and `distinctDistancesFrom` verbatim from
google-deepmind/formal-conjectures
`FormalConjectures/ErdosProblems/652.lean`,
`FormalConjecturesForMathlib/Geometry/2d.lean`, and
`FormalConjecturesForMathlib/Geometry/Metric.lean`, main `9c07ad10`,
fetched live 2026-12-12, Apache-2.0). This package proves, in Lean 4 /
Mathlib `v4.33.1`:

| Theorem | Statement | Source |
|---|---|---|
| `Erdos652.erdos_652.variants.first` | `∀ n ≥ 2, ∃ points : Finset ℝ², points.card = n ∧ ∃ point ∈ points, distinctDistancesFrom points point = 1` | trivial classical variant |

Not claimed: the main statement ($\alpha_k \to \infty$) and the
`product`, `elekes`, `mathialagan`, `kth_lower_bound`, and
`order_sqrt` variants. A Palomar registry scan on 2026-12-12 found no
entry for problem 652, and formal-conjectures states `first` as a
`sorry` with no `formal_proof` link — so no proof was ported;
`Solution.lean` is original.

## Proof

The center $0$ together with $n-1$ points on the unit circle,
$(k/n, \sqrt{1-(k/n)^2})$ for $k = 0, \dots, n-2$. Distinct first
coordinates give $n-1$ distinct points, none equal to $0$, each at
distance exactly $1$ from $0$. Since `distinctDistancesFrom` erases
the center itself before taking distances, the distance image is the
singleton $\{1\}$, of cardinality $1$. Boundary case $n = 2$: center
plus the single point $(0, 1)$.

No `native_decide`, no extra axioms.

## Verify

```bash
lake exe cache get
lake build
lake env lean Solution.lean   # prints the axiom audit
python3 scripts/check-statements.py
python3 -O scripts/check-statements.py
```

CI builds both modules, requires the theorem to depend only on
`propext`, `Classical.choice`, `Quot.sound`, and runs statement
checks with falsifier controls (mutated conclusion `= 2`, mutated
boundary `1 ≤ n`, mutated definition, injected `sorry` must all be
rejected). `Challenge.lean` carries the comparator `sorry` by
design; the solution path has none.

Submission to Palomar and any upstream formal-conjectures PR are
Sven's per-action decisions; nothing here has been submitted.

## License

Apache License 2.0 — see `LICENSE`. Attribution and license scope
for copied/ported material: see `NOTICE.md`.
