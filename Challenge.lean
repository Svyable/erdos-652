/-
  Erdős Problem 652 — Challenge (Palomar-style package).

  The `ℝ²` notation is copied from
  `FormalConjecturesForMathlib/Geometry/2d.lean`, the definition
  `distinctDistancesFrom` from
  `FormalConjecturesForMathlib/Geometry/Metric.lean`, and the theorem
  statement from `FormalConjectures/ErdosProblems/652.lean`
  (google-deepmind/formal-conjectures, `main` 9c07ad10, fetched live
  2026-12-12; Apache License 2.0), where `erdos_652.variants.first` and
  `erdos_652.variants.product` are still `sorry`s with no
  `formal_proof` link. A Palomar registry
  scan on 2026-12-12 found no entry for problem 652.

  Trivial classical variant, formalized from first principles in
  `Solution.lean` — not new mathematics. `Solution.lean` does not
  import this file (Palomar convention: the comparator checks the two
  agree). The main statement (`alpha k → ∞`) and the `elekes`,
  `mathialagan`, `kth_lower_bound`, and `order_sqrt` variants are
  not claimed.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry Finset

open Classical in
/-- Given a finite set of points in a metric space, we define the number of distinct distances
between a given point and all other points.
(Verbatim from FormalConjecturesForMathlib/Geometry/Metric.lean, Apache-2.0;
the `variable {X : Type*} [MetricSpace X]` binders are spelled out.) -/
noncomputable def distinctDistancesFrom {X : Type*} [MetricSpace X] (points : Finset X) (pt : X) : ℕ :=
  #((points.erase pt).image fun x => dist x pt)

namespace Erdos652

/-- It is trivial that $R(x_1)=1$ is possible.
We require $n\geq 2$ because a singleton determines no distances to other points. -/
theorem erdos_652.variants.first (n : ℕ) (hn : 2 ≤ n) :
    ∃ points : Finset ℝ², points.card = n ∧
      ∃ point ∈ points, distinctDistancesFrom points point = 1 := by
  sorry


/-- We always have $R(x_1)R(x_2)\gg n$.
Equivalently, the same bound holds for any two distinct points of the set. -/
theorem erdos_652.variants.product :
    ∃ c : ℝ, 0 < c ∧ ∀ points : Finset ℝ²,
      ∀ p ∈ points, ∀ q ∈ points, p ≠ q →
        c * points.card ≤
          (distinctDistancesFrom points p : ℝ) * distinctDistancesFrom points q := by
  sorry

end Erdos652
