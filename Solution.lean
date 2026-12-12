/-
  Erdős Problem 652, variant `first`: for every `n ≥ 2` some set of
  `n` points in the plane has a point determining exactly one
  distance to the other points.

  Label: unconditional classical formalization of a trivial variant,
  proved from first principles in this file — not new mathematics,
  not a novel resolution, not conditional, not a reduction. No proof
  was ported: formal-conjectures `main` 9c07ad10 (fetched live
  2026-12-12) states `erdos_652.variants.first` as a `sorry` with no
  `formal_proof` link, and a Palomar registry scan on 2026-12-12
  found no entry for problem 652. The `ℝ²` notation (from
  FormalConjecturesForMathlib/Geometry/2d.lean), the definition
  `distinctDistancesFrom` (from
  FormalConjecturesForMathlib/Geometry/Metric.lean), and the theorem
  statement are copied verbatim from formal-conjectures (Apache
  License 2.0); everything else is original to this package. No
  `native_decide`, no extra axioms. The main statement
  (`alpha k → ∞`) and the `product` / `elekes` / `mathialagan` /
  `kth_lower_bound` / `order_sqrt` variants are not claimed.

  Proof: the center `0` together with `n - 1` points on the unit
  circle, namely `(k/n, sqrt (1 - (k/n)^2))` for `k = 0, …, n - 2`.
  Distinct first coordinates give `n - 1` distinct points, each at
  distance exactly `1` from `0`, and `distinctDistancesFrom` erases
  the center itself, so the distance image is the singleton `{1}`.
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
  classical
  set f : ℕ → ℝ² := fun k => WithLp.toLp 2 ![(k : ℝ) / n, Real.sqrt (1 - ((k : ℝ) / n) ^ 2)] with hf
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnorm : ∀ k ∈ Finset.range (n - 1), ‖f k‖ = 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hklt : (k : ℝ) < n := by exact_mod_cast (by omega : k < n)
    have ht0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
    have ht1 : (k : ℝ) / n ≤ 1 := by
      rw [div_le_one hnR]; exact le_of_lt hklt
    have h1 : (0 : ℝ) ≤ 1 - ((k : ℝ) / n) ^ 2 := by nlinarith
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, hf, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt h1]
    rw [show ((k : ℝ) / n) ^ 2 + (1 - ((k : ℝ) / n) ^ 2) = 1 by ring, Real.sqrt_one]
  have hinj : Set.InjOn f (Finset.range (n - 1)) := by
    intro a _ b _ hab
    have h0 : f a 0 = f b 0 := by rw [hab]
    simp only [hf, PiLp.toLp_apply, Matrix.cons_val_zero] at h0
    have habR : (a : ℝ) = b := by
      have h := (div_eq_div_iff hnR.ne' hnR.ne').mp h0
      exact mul_right_cancel₀ hnR.ne' h
    exact_mod_cast habR
  have h0not : (0 : ℝ²) ∉ (Finset.range (n - 1)).image f := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro k hk hfk
    have h := hnorm k (Finset.mem_range.mpr hk)
    rw [hfk] at h
    simp at h
  refine ⟨insert 0 ((Finset.range (n - 1)).image f), ?_, 0, Finset.mem_insert_self _ _, ?_⟩
  · rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injOn hinj,
      Finset.card_range]
    omega
  · unfold distinctDistancesFrom
    rw [Finset.card_eq_one]
    refine ⟨1, ?_⟩
    ext y
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, ⟨hx0, rfl | ⟨k, hk, rfl⟩⟩, rfl⟩
      · exact absurd rfl hx0
      · rw [dist_zero_right]
        exact hnorm k hk
    · intro hy
      refine ⟨f 0, ⟨?_, Or.inr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩, ?_⟩
      · intro hfk
        have h := hnorm 0 (Finset.mem_range.mpr (by omega : 0 < n - 1))
        rw [hfk] at h
        simp at h
      · rw [dist_zero_right, hy]
        exact hnorm 0 (Finset.mem_range.mpr (by omega))

end Erdos652

#print axioms Erdos652.erdos_652.variants.first
