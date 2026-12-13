# Erdős Problem 652, variants `first` and `product`

**Label: unconditional classical formalization (`first` is a trivial
variant; `product` is the classical $R(x_1)R(x_2) \gg n$ bound with
explicit constant $c = 1/4$), proved from first principles — not new
mathematics, not a novel resolution, not conditional, not a
reduction.** Registry-formalization rows only.

For every $n \ge 2$ there is a set of $n$ points in the plane with a
point determining exactly one distinct distance to the other points
(`first`), and for any two distinct points $p, q$ of an $n$-point set
$R(p)R(q) \ge n/4$ where $R$ counts distinct distances to the other
points (`product`) (statements, `ℝ²` notation, and `distinctDistancesFrom` verbatim from
google-deepmind/formal-conjectures
`FormalConjectures/ErdosProblems/652.lean`,
`FormalConjecturesForMathlib/Geometry/2d.lean`, and
`FormalConjecturesForMathlib/Geometry/Metric.lean`, main `9c07ad10`,
fetched live 2026-12-12, Apache-2.0). This package proves, in Lean 4 /
Mathlib `v4.33.1`:

| Theorem | Statement | Source |
|---|---|---|
| `Erdos652.erdos_652.variants.first` | `∀ n ≥ 2, ∃ points : Finset ℝ², points.card = n ∧ ∃ point ∈ points, distinctDistancesFrom points point = 1` | trivial classical variant |
| `Erdos652.erdos_652.variants.product` | `∃ c > 0, ∀ points p q, p ∈ points → q ∈ points → p ≠ q → c * points.card ≤ R(p) * R(q)` with `c = 1/4` | classical $R(x_1)R(x_2)\gg n$ |

Not claimed: the main statement ($\alpha_k \to \infty$) and the
`elekes`, `mathialagan`, `kth_lower_bound`, and `order_sqrt`
variants. A Palomar registry scan on 2026-12-12 found no entry for
problem 652, and formal-conjectures (checked live again 2026-12-12)
states `first` and `product` as `sorry`s with no `formal_proof` link
— so no proof was ported; `Solution.lean` is original. The copied
statement/notation/definition are Apache-2.0 (formal-conjectures);
no other source was used, so no further license attaches.

## Proof

The center $0$ together with $n-1$ points on the unit circle,
$(k/n, \sqrt{1-(k/n)^2})$ for $k = 0, \dots, n-2$. Distinct first
coordinates give $n-1$ distinct points, none equal to $0$, each at
distance exactly $1$ from $0$. Since `distinctDistancesFrom` erases
the center itself before taking distances, the distance image is the
singleton $\{1\}$, of cardinality $1$. Boundary case $n = 2$: center
plus the single point $(0, 1)$.

For `product` ($c = 1/4$): fix distinct $p, q$ in the set. The map
$x \mapsto (\mathrm{dist}\,x\,p, \mathrm{dist}\,x\,q, \mathrm{sign}$
of the cross product of $x-p$ with $q-p)$ is injective on the
remaining $n-2$ points: subtracting the squared distances determines
the inner product of $x-p$ with $q-p$, the Lagrange identity then
determines the squared cross product, the sign fixes the cross
product, and inner + cross products determine $x$ since $q \ne p$.
Hence $n - 2 \le 2R(p)R(q)$; with $R(p), R(q) \ge 1$ this gives
$n \le 4R(p)R(q)$. Boundary cases: $n = 2$ gives $R(p)=R(q)=1$ and
$2 \le 4$; dropping $p \ne q$ is false (a center point with
$R = 1$ and $p = q$ would force $c \cdot n \le 1$ for all $n$), so
the distinctness hypothesis is load-bearing — the falsifier control
in the checker mutates it away and must be rejected. The constant
$c = 1/4$ is sharp: $p=(0,0)$, $q=(1,0)$,
$x=(1/2,\sqrt3/2)$, $y=(1/2,-\sqrt3/2)$ has $n=4$ and
$R(p)=R(q)=1$ (every distance from $p$ or $q$ to another point is
$1$), so no $c > 1/4$ works.

No `native_decide`, no extra axioms.

## Verify

```bash
lake exe cache get
lake build
lake env lean Solution.lean   # prints the axiom audit
python3 scripts/check-statements.py
python3 -O scripts/check-statements.py
```

CI builds both modules, requires both theorems to depend only on
`propext`, `Classical.choice`, `Quot.sound`, and runs statement
checks with falsifier controls (mutated conclusion `= 2`, mutated
boundary `1 ≤ n`, mutated definition, dropped `p ≠ q`, weakened
`c * points.card` bound, injected `sorry` must all be rejected). `Challenge.lean` carries the comparator `sorry` by
design; the solution path has none.

Submission to Palomar and any upstream formal-conjectures PR are
Sven's per-action decisions; nothing here has been submitted.

## License

Apache License 2.0 — see `LICENSE`. Attribution and license scope
for copied/ported material: see `NOTICE.md`.
