import ReviewSmooth446R

/-!
# EP45S1464 (job energy-stepc3-ep45-typed-s1-r1-repair-lean-464)

Repair attempt 1 of ENERGY-STEPC3-EP45-TYPED-Lean. Lean twin of rows of the accepted written 457 clause table.
Named Props (binders, never proved here): `ScalarDecay d A Rs` (457 STATEMENT.md "Named binders", = card (c) wording)
and `P7BallProp` (ENERGY-STEPC3-P7BALL-Lean card (b), "on it" read as the closed ball).
Proved: T1, T3/T12 value rows (`U_insert`, `U2_insert`, `Pr_insert`, `Pi_insert`) and E-P5t (457 PROOF.md section 5)
from `ScalarDecay` alone (`EP5t_of_ScalarDecay`).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315.EP45S1464

open KWA3StaticSlices KWEnergyStepC3H2Model315 EP6Typed432 EP45Typed446

/-- 016E far-field input (457 STATEMENT.md, named binder): `|U - U2| <= A Rs / r` for `r >= Rs`. -/
def ScalarDecay (d : KWTargetApproximation.Data) (A Rs : ℝ) : Prop :=
  ∀ z : SpatialPoint, 0 < z 2 → Rs ≤ KWEnergyStepC3S7Lean246.rad z →
    |KWTargetApproximation.U d (insertTime 0 z) - U2 (insertTime 0 z)| ≤ A * Rs / KWEnergyStepC3S7Lean246.rad z

/-- Laplacian on `EuclideanSpace ℝ (Fin 3)`: trace of the second Frechet derivative. -/
def lapE (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

/-- ENERGY-STEPC3-P7BALL-Lean card (b): unit-ball gradient estimate with constants (3, 5/2) (named binder). -/
def P7BallProp : Prop :=
  ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (N : Set (EuclideanSpace ℝ (Fin 3))) (M0 M2 : ℝ),
    IsOpen N → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ N → ContDiffOn ℝ 2 f N →
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, |f x| ≤ M0) →
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, |lapE f x| ≤ M2) →
    ‖fderiv ℝ f 0‖ ≤ 3 * M0 + 5 / 2 * M2

/-- T1: `U d p = d.scalar (x, w, y)`. -/
theorem U_insert (d : KWTargetApproximation.Data) (z : SpatialPoint) :
    KWTargetApproximation.U d (insertTime 0 z) = d.scalar (z 0, z 1, z 2) := rfl

/-- T7: `U2 p = log (y (x^2 + w^2 + 4/3 y^2))`. -/
theorem U2_insert (z : SpatialPoint) :
    U2 (insertTime 0 z) = Real.log (z 2 * (z 0 ^ 2 + z 1 ^ 2 + 4 / 3 * z 2 ^ 2)) := rfl

/-- T12 (real part): `Re ((zeta - a)(zeta + a)) = x^2 - w^2 - a^2`. -/
theorem Pr_insert (d : KWTargetApproximation.Data) (z : SpatialPoint) :
    KWTargetApproximation.Pr d (insertTime 0 z) = z 0 ^ 2 - z 1 ^ 2 - d.a ^ 2 := by
  have e1 : (insertTime 0 z : KWStaticKWDerivatives.Point) 1 = z 0 := rfl
  have e2 : (insertTime 0 z : KWStaticKWDerivatives.Point) 2 = z 1 := rfl
  simp [e1, e2, KWTargetApproximation.Pr, KWScalarCoordinateBridge.polyRe, KWComplexRootPotential.polynomial,
    KWTargetApproximation.roots, KWComplexRootPotential.factor, Complex.mul_re, Complex.mul_im]
  ring

/-- T12 (imaginary part): `Im ((zeta - a)(zeta + a)) = 2 x w`. -/
theorem Pi_insert (d : KWTargetApproximation.Data) (z : SpatialPoint) :
    KWTargetApproximation.Pi d (insertTime 0 z) = 2 * z 0 * z 1 := by
  have e1 : (insertTime 0 z : KWStaticKWDerivatives.Point) 1 = z 0 := rfl
  have e2 : (insertTime 0 z : KWStaticKWDerivatives.Point) 2 = z 1 := rfl
  simp [e1, e2, KWTargetApproximation.Pi, KWScalarCoordinateBridge.polyIm, KWComplexRootPotential.polynomial,
    KWTargetApproximation.roots, KWComplexRootPotential.factor, Complex.mul_re, Complex.mul_im]
  ring

theorem Pr2_insert (z : SpatialPoint) : Pr2 (insertTime 0 z) = z 0 ^ 2 - z 1 ^ 2 := rfl

theorem Pi2_insert (z : SpatialPoint) : Pi2 (insertTime 0 z) = 2 * z 0 * z 1 := rfl

/-- Algebra for E-P5: the numerator identity over a common denominator `g`. -/
theorem ep5_num (E g c s a : ℝ) (hg : g ≠ 0) :
    (E / g * (c - a ^ 2) - 1 / g * c) ^ 2 + (E / g * s - 1 / g * s) ^ 2 =
      (((E - 1) * c - E * a ^ 2) ^ 2 + ((E - 1) * s) ^ 2) / g ^ 2 := by
  field_simp
  ring

/-- Algebra for E-P5: `|(E-1) zeta^2 - E a^2| <= |E-1| |zeta|^2 + E a^2`, squared, with `zeta^2 = c + i s`. -/
theorem ep5_sq (u E a x w : ℝ) (hE : 0 ≤ E) :
    (u * (x ^ 2 - w ^ 2) - E * a ^ 2) ^ 2 + (u * (2 * x * w)) ^ 2 ≤ (|u| * (x ^ 2 + w ^ 2) + E * a ^ 2) ^ 2 := by
  have hc : |x ^ 2 - w ^ 2| ≤ x ^ 2 + w ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg w]
  have h1 : |u * (x ^ 2 - w ^ 2)| ≤ |u| * (x ^ 2 + w ^ 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  have huc : 0 ≤ |u| * (x ^ 2 + w ^ 2) + u * (x ^ 2 - w ^ 2) := by
    linarith [neg_abs_le (u * (x ^ 2 - w ^ 2))]
  have hEa : 0 ≤ E * a ^ 2 := mul_nonneg hE (sq_nonneg _)
  have hpos := mul_nonneg hEa huc
  have hdiff : (|u| * (x ^ 2 + w ^ 2) + E * a ^ 2) ^ 2 -
      ((u * (x ^ 2 - w ^ 2) - E * a ^ 2) ^ 2 + (u * (2 * x * w)) ^ 2) =
      2 * ((E * a ^ 2) * (|u| * (x ^ 2 + w ^ 2) + u * (x ^ 2 - w ^ 2))) := by
    linear_combination (x ^ 2 + w ^ 2) ^ 2 * sq_abs u
  linarith

/-- `exp (-h) <= 2` and `|exp (-h) - 1| <= 2 |h|` for `|h| <= 3/8`. -/
theorem exp_bounds (h : ℝ) (hh : |h| ≤ 3 / 8) : |Real.exp (-h) - 1| ≤ 2 * |h| ∧ Real.exp (-h) ≤ 2 := by
  have hu : |Real.exp (-h) - 1| ≤ 2 * |h| := by
    have := Real.abs_exp_sub_one_le (x := -h) (by rw [abs_neg]; linarith)
    simpa [abs_neg] using this
  refine ⟨hu, ?_⟩
  have := (abs_le.mp hu).2
  linarith

/-- The E-P5 pointwise estimate on reals (457 PROOF.md section 5), `u = h + log g`. -/
theorem ep5_real (x w y a h : ℝ) (hy : 0 < y) (hh : |h| ≤ 3 / 8) :
    y * Real.sqrt ((Real.exp (-(h + Real.log (y * (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2)))) * (x ^ 2 - w ^ 2 - a ^ 2) -
        Real.exp (-Real.log (y * (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2))) * (x ^ 2 - w ^ 2)) ^ 2 +
      (Real.exp (-(h + Real.log (y * (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2)))) * (2 * x * w) -
        Real.exp (-Real.log (y * (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2))) * (2 * x * w)) ^ 2) ≤
      2 * |h| + 2 * a ^ 2 / (x ^ 2 + w ^ 2 + y ^ 2) := by
  have hq0 : 0 < x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2 := by positivity
  have hr0 : 0 < x ^ 2 + w ^ 2 + y ^ 2 := by positivity
  have hg0 : 0 < y * (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2) := mul_pos hy hq0
  obtain ⟨hu, hE2⟩ := exp_bounds h hh
  have hE0 : 0 < Real.exp (-h) := Real.exp_pos _
  have e1 : Real.exp (-(h + Real.log (y * (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2)))) =
      Real.exp (-h) / (y * (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hg0]
    ring
  have e2 : Real.exp (-Real.log (y * (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2))) =
      1 / (y * (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2)) := by
    rw [Real.exp_neg, Real.exp_log hg0, one_div]
  rw [e1, e2, ep5_num _ _ _ _ _ hg0.ne', Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hg0.le,
    ← mul_div_assoc, mul_div_mul_left _ _ hy.ne']
  have hK := ep5_sq (Real.exp (-h) - 1) (Real.exp (-h)) a x w hE0.le
  have hK0 : 0 ≤ |Real.exp (-h) - 1| * (x ^ 2 + w ^ 2) + Real.exp (-h) * a ^ 2 := by positivity
  have hsN := Real.sqrt_le_iff.mpr ⟨hK0, hK⟩
  have hρq : x ^ 2 + w ^ 2 ≤ x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2 := by nlinarith [sq_nonneg y]
  have hrq : x ^ 2 + w ^ 2 + y ^ 2 ≤ x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2 := by nlinarith [sq_nonneg y]
  have t1 : |Real.exp (-h) - 1| * (x ^ 2 + w ^ 2) / (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2) ≤ 2 * |h| := by
    rw [div_le_iff₀ hq0]
    calc |Real.exp (-h) - 1| * (x ^ 2 + w ^ 2) ≤ |Real.exp (-h) - 1| * (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2) :=
          mul_le_mul_of_nonneg_left hρq (abs_nonneg _)
      _ ≤ 2 * |h| * (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2) := mul_le_mul_of_nonneg_right hu hq0.le
  have t2 : Real.exp (-h) * a ^ 2 / (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2) ≤ 2 * a ^ 2 / (x ^ 2 + w ^ 2 + y ^ 2) :=
    calc Real.exp (-h) * a ^ 2 / (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2)
        ≤ 2 * a ^ 2 / (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hE2 (sq_nonneg _)) hq0.le
      _ ≤ 2 * a ^ 2 / (x ^ 2 + w ^ 2 + y ^ 2) := div_le_div_of_nonneg_left (by positivity) hr0 hrq
  calc Real.sqrt (((Real.exp (-h) - 1) * (x ^ 2 - w ^ 2) - Real.exp (-h) * a ^ 2) ^ 2 +
        ((Real.exp (-h) - 1) * (2 * x * w)) ^ 2) / (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2)
      ≤ (|Real.exp (-h) - 1| * (x ^ 2 + w ^ 2) + Real.exp (-h) * a ^ 2) / (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2) :=
        div_le_div_of_nonneg_right hsN hq0.le
    _ = |Real.exp (-h) - 1| * (x ^ 2 + w ^ 2) / (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2) +
        Real.exp (-h) * a ^ 2 / (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2) := add_div _ _ _
    _ ≤ 2 * |h| + 2 * a ^ 2 / (x ^ 2 + w ^ 2 + y ^ 2) := add_le_add t1 t2

/-- `F d z` in coordinates, with `h = U - U2`. -/
theorem F_eq (d : KWTargetApproximation.Data) (z : SpatialPoint) :
    F d z = Real.sqrt ((Real.exp (-((KWTargetApproximation.U d (insertTime 0 z) - U2 (insertTime 0 z)) +
        Real.log (z 2 * (z 0 ^ 2 + z 1 ^ 2 + 4 / 3 * z 2 ^ 2)))) * (z 0 ^ 2 - z 1 ^ 2 - d.a ^ 2) -
        Real.exp (-Real.log (z 2 * (z 0 ^ 2 + z 1 ^ 2 + 4 / 3 * z 2 ^ 2))) * (z 0 ^ 2 - z 1 ^ 2)) ^ 2 +
      (Real.exp (-((KWTargetApproximation.U d (insertTime 0 z) - U2 (insertTime 0 z)) +
        Real.log (z 2 * (z 0 ^ 2 + z 1 ^ 2 + 4 / 3 * z 2 ^ 2)))) * (2 * z 0 * z 1) -
        Real.exp (-Real.log (z 2 * (z 0 ^ 2 + z 1 ^ 2 + 4 / 3 * z 2 ^ 2))) * (2 * z 0 * z 1)) ^ 2) := by
  have hU : (KWTargetApproximation.U d (insertTime 0 z) - U2 (insertTime 0 z)) +
      Real.log (z 2 * (z 0 ^ 2 + z 1 ^ 2 + 4 / 3 * z 2 ^ 2)) = KWTargetApproximation.U d (insertTime 0 z) := by
    rw [U2_insert]; ring
  rw [hU, F, dfr, dfi, Pr_insert, Pi_insert, Pr2_insert, Pi2_insert, U2_insert]

/-- **E-P5t from ScalarDecay alone** (457 PROOF.md section 5; no S1, no P7BallProp, no smoothness). -/
theorem EP5t_of_ScalarDecay (d : KWTargetApproximation.Data) (A Rs : ℝ) (ha : 0 < d.a) (hRs : 4 * d.a ≤ Rs)
    (hDec : ScalarDecay d A Rs) : EP5t d A Rs := by
  intro z hz hr
  rw [F_eq]
  have hRs0 : 0 < Rs := by linarith
  have hr1 : max (4 / 3) (8 * A / 3) * Rs ≤ KWEnergyStepC3S7Lean246.rad z := hr
  have hr43 : 4 / 3 * Rs ≤ KWEnergyStepC3S7Lean246.rad z :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hRs0.le) hr1
  have hr83 : 8 * A / 3 * Rs ≤ KWEnergyStepC3S7Lean246.rad z :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hRs0.le) hr1
  have hrpos : 0 < KWEnergyStepC3S7Lean246.rad z := by linarith
  have hRr : Rs ≤ KWEnergyStepC3S7Lean246.rad z := by linarith
  have hD := hDec z hz hRr
  set h := KWTargetApproximation.U d (insertTime 0 z) - U2 (insertTime 0 z) with hhdef
  have hARr : A * Rs / KWEnergyStepC3S7Lean246.rad z ≤ 3 / 8 := by
    rw [div_le_iff₀ hrpos]; linarith
  have hh : |h| ≤ 3 / 8 := le_trans hD hARr
  have hrad2 : KWEnergyStepC3S7Lean246.rad z ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    unfold KWEnergyStepC3S7Lean246.rad; rw [Real.sq_sqrt (by positivity)]
  have key := ep5_real (z 0) (z 1) (z 2) d.a h hz hh
  rw [← hrad2] at key
  have h2 : 2 * |h| ≤ 2 * A * Rs / KWEnergyStepC3S7Lean246.rad z := by
    have e : 2 * A * Rs / KWEnergyStepC3S7Lean246.rad z = 2 * (A * Rs / KWEnergyStepC3S7Lean246.rad z) := by ring
    rw [e]; linarith
  linarith

end KWEnergyStepC3H2Model315.EP45S1464
