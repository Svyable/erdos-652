/-
  Erdős Problem 652, variants `first` and `product`: for every `n ≥ 2` some set of
  `n` points in the plane has a point determining exactly one
  distance to the other points; and for any two distinct points
  `p, q` of an `n`-point set, `R(p) R(q) ≥ n / 4` where `R` counts
  distinct distances to the other points.

  Label: unconditional classical formalization of a trivial variant,
  proved from first principles in this file — not new mathematics,
  not a novel resolution, not conditional, not a reduction. No proof
  was ported: formal-conjectures `main` 9c07ad10 (fetched live
  2026-12-12) states `erdos_652.variants.first` and
  `erdos_652.variants.product` as `sorry`s with no
  `formal_proof` link, and a Palomar registry scan on 2026-12-12
  found no entry for problem 652. The `ℝ²` notation (from
  FormalConjecturesForMathlib/Geometry/2d.lean), the definition
  `distinctDistancesFrom` (from
  FormalConjecturesForMathlib/Geometry/Metric.lean), and the theorem
  statement are copied verbatim from formal-conjectures (Apache
  License 2.0); everything else is original to this package. No
  `native_decide`, no extra axioms. The main statement
  (`alpha k → ∞`) and the `elekes` / `mathialagan` /
  `kth_lower_bound` / `order_sqrt` variants are not claimed.
  `product` is the classical `R(x_1) R(x_2) ≫ n` bound with the
  explicit constant `c = 1 / 4`: the map
  `x ↦ (dist x p, dist x q, sign of the cross product of `x - p`
  with `q - p`)` is injective (the two distances determine the
  inner product of `x - p` with `q - p` and, by the Lagrange
  identity, the squared cross product; the sign then fixes the
  cross product, and the pair determines `x`), so
  `n - 2 ≤ 2 R(p) R(q)`, and `R(p), R(q) ≥ 1` gives `n ≤ 4 R(p) R(q)`.

  Proof: the center `0` together with `n - 1` points on the unit
  circle, namely `(k/n, sqrt (1 - (k/n)^2))` for `k = 0, …, n - 2`.
  Distinct first coordinates give `n - 1` distinct points, each at
  distance exactly `1` from `0`, and `distinctDistancesFrom` erases
  the center itself, so the distance image is the singleton `{1}`.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Prod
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

/-- Squared distance in coordinates. -/
private theorem dist_sq_coords (x p : ℝ²) :
    (dist x p) ^ 2 = (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  rw [Real.sq_sqrt (by positivity)]
  rw [Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

set_option linter.style.haveILetI false in
theorem erdos_652.variants.product :
    ∃ c : ℝ, 0 < c ∧ ∀ points : Finset ℝ²,
      ∀ p ∈ points, ∀ q ∈ points, p ≠ q →
        c * points.card ≤
          (distinctDistancesFrom points p : ℝ) * distinctDistancesFrom points q := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro points p hp q hq hpq
  -- match the `Classical` DecidableEq instance baked into `distinctDistancesFrom`
  letI : DecidableEq ℝ² := fun a b => Classical.propDecidable (a = b)
  -- abbreviations for the two distance images
  set Rp := distinctDistancesFrom points p with hRp
  set Rq := distinctDistancesFrom points q with hRq
  -- cross product (signed area) of `x - p` with `q - p`
  set t : ℝ² → ℝ := fun x => (x 0 - p 0) * (q 1 - p 1) - (x 1 - p 1) * (q 0 - p 0) with ht
  set S : Finset ℝ² := (points.erase p).erase q with hS
  set A : Finset ℝ := (points.erase p).image fun x => dist x p with hA
  set B : Finset ℝ := (points.erase q).image fun x => dist x q with hB
  set f : ℝ² → (ℝ × ℝ) × Bool := fun x => ((dist x p, dist x q), decide (0 ≤ t x)) with hf
  have hcardS : S.card = points.card - 2 := by
    rw [hS, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hpq, hq⟩),
      Finset.card_erase_of_mem hp]
    omega
  have hRp1 : 1 ≤ Rp := by
    rw [hRp]
    unfold distinctDistancesFrom
    rw [Finset.one_le_card]
    exact ⟨dist q p, Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨Ne.symm hpq, hq⟩, rfl⟩⟩
  have hRq1 : 1 ≤ Rq := by
    rw [hRq]
    unfold distinctDistancesFrom
    rw [Finset.one_le_card]
    exact ⟨dist p q, Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hpq, hp⟩, rfl⟩⟩
  -- the map is injective on S
  have hinj : Set.InjOn f S := by
    intro x _hx y _hy hxy
    simp only [hf, Prod.mk.injEq] at hxy
    obtain ⟨⟨hdp, hdq⟩, hsign⟩ := hxy
    -- squared-distance equations
    have e1 : (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2
        = (y 0 - p 0) ^ 2 + (y 1 - p 1) ^ 2 := by
      rw [← dist_sq_coords, ← dist_sq_coords, hdp]
    have e2 : (x 0 - q 0) ^ 2 + (x 1 - q 1) ^ 2
        = (y 0 - q 0) ^ 2 + (y 1 - q 1) ^ 2 := by
      rw [← dist_sq_coords, ← dist_sq_coords, hdq]
    -- s := inner product of `x - p` with `q - p` is determined
    set a : ℝ := q 0 - p 0 with ha
    set b : ℝ := q 1 - p 1 with hb
    have hab : a ^ 2 + b ^ 2 ≠ 0 := by
      intro h
      have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      apply hpq
      ext i
      fin_cases i
      · change p 0 = q 0; linarith [ha, ha0]
      · change p 1 = q 1; linarith [hb, hb0]
    have hs : a * (x 0 - p 0) + b * (x 1 - p 1)
        = a * (y 0 - p 0) + b * (y 1 - p 1) := by
      simp only [ha, hb]
      linear_combination (e1 - e2) / 2
    -- t^2 is determined (Lagrange identity)
    have ht2 : (t x) ^ 2 = (t y) ^ 2 := by
      have lagx : (t x) ^ 2 + (a * (x 0 - p 0) + b * (x 1 - p 1)) ^ 2
          = (a ^ 2 + b ^ 2) * ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2) := by
        simp only [ht, ha, hb]; ring
      have lagy : (t y) ^ 2 + (a * (y 0 - p 0) + b * (y 1 - p 1)) ^ 2
          = (a ^ 2 + b ^ 2) * ((y 0 - p 0) ^ 2 + (y 1 - p 1) ^ 2) := by
        simp only [ht, ha, hb]; ring
      rw [hs] at lagx
      rw [e1] at lagx
      linarith [lagx, lagy]
    -- same sign branch gives t x = t y
    have hteq : t x = t y := by
      have hiff : (0 ≤ t x) ↔ (0 ≤ t y) := decide_eq_decide.mp hsign
      have hfactor : (t x - t y) * (t x + t y) = 0 := by
        linear_combination ht2
      rcases mul_eq_zero.mp hfactor with h | h
      · linarith
      · by_cases hx0 : 0 ≤ t x
        · have hy0 : 0 ≤ t y := hiff.mp hx0
          linarith
        · have hy0 : ¬ 0 ≤ t y := fun hy => hx0 (hiff.mpr hy)
          push Not at hx0 hy0
          linarith
    -- s and t determine the coordinates
    have ht' : b * (x 0 - p 0) - a * (x 1 - p 1)
        = b * (y 0 - p 0) - a * (y 1 - p 1) := by
      have h := hteq
      simp only [ht, ha, hb] at h
      simp only [ha, hb]
      linarith [h]
    ext i
    fin_cases i
    · have key : (a ^ 2 + b ^ 2) * (x 0 - p 0) = (a ^ 2 + b ^ 2) * (y 0 - p 0) := by
        linear_combination a * hs + b * ht'
      have hcoord := mul_left_cancel₀ hab key
      change x 0 = y 0; linarith
    · have key : (a ^ 2 + b ^ 2) * (x 1 - p 1) = (a ^ 2 + b ^ 2) * (y 1 - p 1) := by
        linear_combination b * hs - a * ht'
      have hcoord := mul_left_cancel₀ hab key
      change x 1 = y 1; linarith
  -- counting
  have hmaps : ∀ x ∈ S, f x ∈ (A ×ˢ B) ×ˢ (Finset.univ : Finset Bool) := by
    intro x hx
    simp only [hS, Finset.mem_erase] at hx
    obtain ⟨hxq, hxp, hxmem⟩ := hx
    simp only [hf, Finset.mem_product, Finset.mem_univ, and_true]
    constructor
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxp, hxmem⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxq, hxmem⟩, rfl⟩
  have hcount : S.card ≤ Rp * Rq * 2 := by
    have h := Finset.card_le_card_of_injOn f hmaps hinj
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h
    have hAcard : A.card = Rp := rfl
    have hBcard : B.card = Rq := rfl
    rw [hAcard, hBcard] at h
    omega
  have hPR : 1 ≤ Rp * Rq := Nat.mul_pos hRp1 hRq1
  have hnat : points.card ≤ 4 * (Rp * Rq) := by omega
  have hreal : (points.card : ℝ) ≤ 4 * (Rp * Rq : ℕ) := by exact_mod_cast hnat
  push_cast at hreal
  linarith

end Erdos652

#print axioms Erdos652.erdos_652.variants.first
#print axioms Erdos652.erdos_652.variants.product
