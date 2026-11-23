/-
  Packet 091 — parent integration module (clause (i) of P091).

  The three helper lanes are consumed through the explicit `Suppliers091` record, so
  this module compiles against the frozen statements while the lanes build.  Nothing
  here assumes a sign, the identity, an endpoint limit of `S`, or remainder
  integrability; every such fact is either proved here or listed in `Suppliers091`
  and discharged in `FamilyIFinal091`.
-/
import SeedData091
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWFamilyI091

open Set Filter Topology MeasureTheory

/-- The exact facts supplied by lanes A (seed calculus) and B (finite algebra).
    Each field is the literal statement dispatched to the lane. -/
structure Suppliers091 : Prop where
  sqPos : ∀ h : ℝ, 0 < h → h < 1 → 0 < sq h
  sqSq : ∀ h : ℝ, 0 < h → h < 1 → (sq h) ^ 2 = 1 - h ^ 2
  derivF0 : ∀ h : ℝ, HasDerivAt f0 2 h
  derivF1 : ∀ h : ℝ, HasDerivAt f1 (2 * h) h
  derivF2 : ∀ h : ℝ, 0 < h → h < 1 → HasDerivAt f2 ((1 - 2 * h ^ 2) / sq h) h
  m01neg : ∀ h : ℝ, 0 < h → h < 1 → M01 h < 0
  m02neg : ∀ h : ℝ, 0 < h → h < 1 → M02 h < 0
  m12neg : ∀ h : ℝ, 0 < h → h < 1 → M12 h < 0
  algebra : ∀ h s y0 y1 y2 d0 d1 d2 : ℝ, 0 < h → h < 1 → 0 < s → s ^ 2 = 1 - h ^ 2 →
    ((1 - h ^ 2) * (1 * d0 ^ 2 + 2 * d1 ^ 2 + 2 * d2 ^ 2)
      + (2 * (1 - h ^ 2) / h ^ 2 * y0 ^ 2
          + (4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2 * y1 ^ 2
          + (8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2)) * y2 ^ 2
          + 2 * (-4 * h) * y0 * y1
          + 2 * (-4 * s * (1 + h ^ 2) / h ^ 2) * y0 * y2
          + 2 * (-8 * h * s) * y1 * y2))
    - ((1 * (1 - h ^ 2) * (2 * h) ^ 2 * ((d0 * (2 * h) - y0 * 2) / (2 * h) ^ 2) ^ 2
        + 2 * (1 - h ^ 2) * (h ^ 2) ^ 2 * ((d1 * h ^ 2 - y1 * (2 * h)) / (h ^ 2) ^ 2) ^ 2
        + 2 * (1 - h ^ 2) * (h * s) ^ 2
            * ((d2 * (h * s) - y2 * ((1 - 2 * h ^ 2) / s)) / (h * s) ^ 2) ^ 2)
      + ((4 * h) * (2 * h) * h ^ 2 * (y0 / (2 * h) - y1 / h ^ 2) ^ 2
        + (4 * s * (1 + h ^ 2) / h ^ 2) * (2 * h) * (h * s) * (y0 / (2 * h) - y2 / (h * s)) ^ 2
        + (8 * h * s) * h ^ 2 * (h * s) * (y1 / h ^ 2 - y2 / (h * s)) ^ 2))
    = ((-1 / h ^ 2 - 1) * y0 ^ 2 + 2 * ((1 - h ^ 2) / h) * y0 * d0
      + (-4 / h ^ 2 - 4) * y1 ^ 2 + 2 * (4 * (1 - h ^ 2) / h) * y1 * d1
      + (-2 / h ^ 2 - 4) * y2 ^ 2 + 2 * (2 * (1 - 2 * h ^ 2) / h) * y2 * d2)

variable {y : ℝ → (Fin 3 → ℝ)}

theorem hasDerivAt_coord (hy : Y091 y) (i : Fin 3) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => y t i) (dy y i h) h := by
  have hd : DifferentiableAt ℝ (fun t => y t i) h :=
    ((hy.smooth i).differentiableOn le_rfl h hh).differentiableAt (isOpen_Ioo.mem_nhds hh)
  exact hd.hasDerivAt

theorem contOn_coord (hy : Y091 y) (i : Fin 3) :
    ContinuousOn (fun t => y t i) (Ioo (0 : ℝ) 1) := (hy.smooth i).continuousOn

theorem contOn_dy (hy : Y091 y) (i : Fin 3) :
    ContinuousOn (fun t => dy y i t) (Ioo (0 : ℝ) 1) :=
  (hy.smooth i).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl

theorem contOn_sq : ContinuousOn sq (Ioo (0 : ℝ) 1) :=
  (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn

theorem ne_zero_of_mem {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : h ≠ 0 := ne_of_gt hh.1

theorem one_sub_sq_ne {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : (1 : ℝ) - h ^ 2 ≠ 0 := by
  have : h ^ 2 < 1 := by nlinarith [hh.1, hh.2]
  linarith

/-- The three quotient derivatives, computed by the true quotient rule. -/
theorem du0_eq (Sp : Suppliers091) (hy : Y091 y) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    du0 y h = (dy y 0 h * f0 h - y h 0 * 2) / (f0 h) ^ 2 := by
  have hne : f0 h ≠ 0 := by
    have : (0 : ℝ) < 2 * h := by linarith [hh.1]
    simpa [f0] using ne_of_gt this
  exact ((hasDerivAt_coord hy 0 hh).div (Sp.derivF0 h) hne).deriv

theorem du1_eq (Sp : Suppliers091) (hy : Y091 y) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    du1 y h = (dy y 1 h * f1 h - y h 1 * (2 * h)) / (f1 h) ^ 2 := by
  have hne : f1 h ≠ 0 := by
    have h0 : (0 : ℝ) < h := hh.1
    have : (0 : ℝ) < h ^ 2 := by positivity
    simpa [f1] using ne_of_gt this
  exact ((hasDerivAt_coord hy 1 hh).div (Sp.derivF1 h) hne).deriv

theorem du2_eq (Sp : Suppliers091) (hy : Y091 y) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    du2 y h = (dy y 2 h * f2 h - y h 2 * ((1 - 2 * h ^ 2) / sq h)) / (f2 h) ^ 2 := by
  have hs : 0 < sq h := Sp.sqPos h hh.1 hh.2
  have hne : f2 h ≠ 0 := by
    have : (0 : ℝ) < h * sq h := mul_pos hh.1 hs
    simpa [f2] using ne_of_gt this
  exact ((hasDerivAt_coord hy 2 hh).div (Sp.derivF2 h hh.1 hh.2) hne).deriv

/-- The explicit derivative of the boundary form `S`, written exactly as the
    product/quotient rules produce it.  No sign or identity is assumed here. -/
noncomputable def Dexp (y : ℝ → (Fin 3 → ℝ)) (h : ℝ) : ℝ :=
  ((-1 / h ^ 2 - 1) * (y h 0) ^ 2 + (1 - h ^ 2) / h * (2 * y h 0 * dy y 0 h)
    + ((-4 / h ^ 2 - 4) * (y h 1) ^ 2 + 4 * (1 - h ^ 2) / h * (2 * y h 1 * dy y 1 h)))
  + ((-2 / h ^ 2 - 4) * (y h 2) ^ 2 + 2 * (1 - 2 * h ^ 2) / h * (2 * y h 2 * dy y 2 h))

theorem hasDerivAt_S_Dexp (hy : Y091 y) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => KWFamilyI091.S y t) (Dexp y h) h := by
  have h0 : (0 : ℝ) < h := hh.1
  have hne : h ≠ 0 := ne_of_gt h0
  have hid : HasDerivAt (fun t : ℝ => t) 1 h := hasDerivAt_id h
  have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * h)) h := by
    simpa using ((hasDerivAt_pow 2 h).const_sub 1)
  have hc0 : HasDerivAt (fun t : ℝ => (1 - t ^ 2) / t) (-1 / h ^ 2 - 1) h := by
    have := hsub.div hid hne
    convert this using 1
    field_simp
    ring
  have hc1 : HasDerivAt (fun t : ℝ => 4 * (1 - t ^ 2) / t) (-4 / h ^ 2 - 4) h := by
    have := (hsub.const_mul (4 : ℝ)).div hid hne
    convert this using 1
    field_simp
    ring
  have hsub2 : HasDerivAt (fun t : ℝ => 2 * (1 - 2 * t ^ 2)) (2 * -(2 * (2 * h))) h := by
    have : HasDerivAt (fun t : ℝ => 1 - 2 * t ^ 2) (-(2 * (2 * h))) h := by
      simpa using (((hasDerivAt_pow 2 h).const_mul (2 : ℝ)).const_sub 1)
    simpa using this.const_mul (2 : ℝ)
  have hc2 : HasDerivAt (fun t : ℝ => 2 * (1 - 2 * t ^ 2) / t) (-2 / h ^ 2 - 4) h := by
    have := hsub2.div hid hne
    convert this using 1
    field_simp
    ring
  have hy0 : HasDerivAt (fun t => (y t 0) ^ 2) (2 * y h 0 * dy y 0 h) h := by
    simpa using (hasDerivAt_coord hy 0 hh).pow 2
  have hy1 : HasDerivAt (fun t => (y t 1) ^ 2) (2 * y h 1 * dy y 1 h) h := by
    simpa using (hasDerivAt_coord hy 1 hh).pow 2
  have hy2 : HasDerivAt (fun t => (y t 2) ^ 2) (2 * y h 2 * dy y 2 h) h := by
    simpa using (hasDerivAt_coord hy 2 hh).pow 2
  have hmain := ((hc0.mul hy0).add (hc1.mul hy1)).add (hc2.mul hy2)
  exact hmain

/-- The expanded remainder, with the three quotient derivatives eliminated by the
    quotient rule.  Purely a bookkeeping form of `R`. -/
noncomputable def Rexp (y : ℝ → (Fin 3 → ℝ)) (h : ℝ) : ℝ :=
  (1 * (1 - h ^ 2) * (2 * h) ^ 2 * ((dy y 0 h * (2 * h) - y h 0 * 2) / (2 * h) ^ 2) ^ 2
    + 2 * (1 - h ^ 2) * (h ^ 2) ^ 2 * ((dy y 1 h * h ^ 2 - y h 1 * (2 * h)) / (h ^ 2) ^ 2) ^ 2
    + 2 * (1 - h ^ 2) * (h * sq h) ^ 2
        * ((dy y 2 h * (h * sq h) - y h 2 * ((1 - 2 * h ^ 2) / sq h)) / (h * sq h) ^ 2) ^ 2)
  + ((4 * h) * (2 * h) * h ^ 2 * (y h 0 / (2 * h) - y h 1 / h ^ 2) ^ 2
    + (4 * sq h * (1 + h ^ 2) / h ^ 2) * (2 * h) * (h * sq h)
        * (y h 0 / (2 * h) - y h 2 / (h * sq h)) ^ 2
    + (8 * h * sq h) * h ^ 2 * (h * sq h) * (y h 1 / h ^ 2 - y h 2 / (h * sq h)) ^ 2)

theorem R_eq_Rexp (Sp : Suppliers091) (hy : Y091 y) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    R y h = Rexp y h := by
  simp only [R, Rexp, du0_eq Sp hy hh, du1_eq Sp hy hh, du2_eq Sp hy hh,
    pw, f0, f1, f2, M01, M02, M12, u0, u1, u2]
  ring

/-- The pointwise ground-state identity: `E - R` is exactly the derivative of the
    boundary form.  This is where lane B's finite algebra is consumed. -/
theorem energy_sub_remainder (Sp : Suppliers091) (hy : Y091 y) {h : ℝ}
    (hh : h ∈ Ioo (0 : ℝ) 1) : E y h - R y h = Dexp y h := by
  have hB := Sp.algebra h (sq h) (y h 0) (y h 1) (y h 2) (dy y 0 h) (dy y 1 h) (dy y 2 h)
    hh.1 hh.2 (Sp.sqPos h hh.1 hh.2) (Sp.sqSq h hh.1 hh.2)
  rw [R_eq_Rexp Sp hy hh]
  simp only [E, Rexp, Dexp, pw, M00, M11, M22, M01, M02, M12]
  linear_combination hB

theorem hasDerivAt_S (Sp : Suppliers091) (hy : Y091 y) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => KWFamilyI091.S y t) (E y h - R y h) h := by
  rw [energy_sub_remainder Sp hy hh]
  exact hasDerivAt_S_Dexp hy hh

/-! ### Continuity and interval integrability on compact subintervals -/

theorem contOn_M00 : ContinuousOn M00 (Ioo (0 : ℝ) 1) := by
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro t ht; have h0 : (0:ℝ) < t := ht.1; positivity

theorem contOn_M11 : ContinuousOn M11 (Ioo (0 : ℝ) 1) := by
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro t ht; have h0 : (0:ℝ) < t := ht.1; positivity

theorem contOn_M22 : ContinuousOn M22 (Ioo (0 : ℝ) 1) := by
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro t ht
  have h0 : (0:ℝ) < t := ht.1
  have h1 : t < 1 := ht.2
  have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
  positivity

theorem contOn_M01 : ContinuousOn M01 (Ioo (0 : ℝ) 1) :=
  (continuous_const.mul continuous_id).continuousOn

theorem contOn_M02 : ContinuousOn M02 (Ioo (0 : ℝ) 1) := by
  apply ContinuousOn.div (ContinuousOn.mul (continuousOn_const.mul contOn_sq) (by fun_prop))
    (by fun_prop)
  intro t ht; have h0 : (0:ℝ) < t := ht.1; positivity

theorem contOn_M12 : ContinuousOn M12 (Ioo (0 : ℝ) 1) :=
  ((continuous_const.mul continuous_id).continuousOn).mul contOn_sq

theorem contOn_E (hy : Y091 y) : ContinuousOn (fun t => E y t) (Ioo (0 : ℝ) 1) := by
  have cy0 := contOn_coord hy 0
  have cy1 := contOn_coord hy 1
  have cy2 := contOn_coord hy 2
  have cd0 := contOn_dy hy 0
  have cd1 := contOn_dy hy 1
  have cd2 := contOn_dy hy 2
  simp only [E, pw]
  refine ContinuousOn.add (ContinuousOn.mul (by fun_prop) ?_) ?_
  · exact ((continuousOn_const.mul (cd0.pow 2)).add (continuousOn_const.mul (cd1.pow 2))).add
      (continuousOn_const.mul (cd2.pow 2))
  · exact ((((((contOn_M00.mul (cy0.pow 2)).add (contOn_M11.mul (cy1.pow 2))).add
      (contOn_M22.mul (cy2.pow 2))).add
      (((continuousOn_const.mul contOn_M01).mul cy0).mul cy1)).add
      (((continuousOn_const.mul contOn_M02).mul cy0).mul cy2)).add
      (((continuousOn_const.mul contOn_M12).mul cy1).mul cy2))

theorem contOn_Dexp (hy : Y091 y) : ContinuousOn (fun t => Dexp y t) (Ioo (0 : ℝ) 1) := by
  have cy0 := contOn_coord hy 0
  have cy1 := contOn_coord hy 1
  have cy2 := contOn_coord hy 2
  have cd0 := contOn_dy hy 0
  have cd1 := contOn_dy hy 1
  have cd2 := contOn_dy hy 2
  have hsq : ∀ t ∈ Ioo (0:ℝ) 1, (t:ℝ) ^ 2 ≠ 0 := by
    intro t ht; have h0 : (0:ℝ) < t := ht.1; positivity
  have hid : ∀ t ∈ Ioo (0:ℝ) 1, (t:ℝ) ≠ 0 := fun t ht => ne_of_gt ht.1
  have q0 : ContinuousOn (fun t : ℝ => -1 / t ^ 2 - 1) (Ioo (0:ℝ) 1) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) hsq).sub (by fun_prop)
  have q1 : ContinuousOn (fun t : ℝ => -4 / t ^ 2 - 4) (Ioo (0:ℝ) 1) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) hsq).sub (by fun_prop)
  have q2 : ContinuousOn (fun t : ℝ => -2 / t ^ 2 - 4) (Ioo (0:ℝ) 1) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) hsq).sub (by fun_prop)
  have r0 : ContinuousOn (fun t : ℝ => (1 - t ^ 2) / t) (Ioo (0:ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) hid
  have r1 : ContinuousOn (fun t : ℝ => 4 * (1 - t ^ 2) / t) (Ioo (0:ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) hid
  have r2 : ContinuousOn (fun t : ℝ => 2 * (1 - 2 * t ^ 2) / t) (Ioo (0:ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) hid
  simp only [Dexp]
  exact ((q0.mul (cy0.pow 2)).add
      (r0.mul ((continuousOn_const.mul cy0).mul cd0)) |>.add
    ((q1.mul (cy1.pow 2)).add (r1.mul ((continuousOn_const.mul cy1).mul cd1)))).add
    ((q2.mul (cy2.pow 2)).add (r2.mul ((continuousOn_const.mul cy2).mul cd2)))

theorem contOn_R (Sp : Suppliers091) (hy : Y091 y) :
    ContinuousOn (fun t => R y t) (Ioo (0 : ℝ) 1) := by
  refine ((contOn_E hy).sub (contOn_Dexp hy)).congr ?_
  intro t ht
  have hkey := energy_sub_remainder Sp hy ht
  show R y t = E y t - Dexp y t
  linarith

/-! ### Clause (i) of P091 -/

theorem familyI_remainder_nonneg091 (Sp : Suppliers091) (hy : Y091 y) {h : ℝ}
    (hh : h ∈ Ioo (0 : ℝ) 1) : 0 ≤ R y h := by
  have h0 : (0:ℝ) < h := hh.1
  have h1 : h < 1 := hh.2
  have hsqp : 0 < sq h := Sp.sqPos h h0 h1
  have hpw : (0:ℝ) ≤ pw h := by simp only [pw]; nlinarith
  have hf0 : (0:ℝ) < f0 h := by simp only [f0]; linarith
  have hf1 : (0:ℝ) < f1 h := by simp only [f1]; positivity
  have hf2 : (0:ℝ) < f2 h := by simp only [f2]; exact mul_pos h0 hsqp
  have n01 : (0:ℝ) ≤ -M01 h := le_of_lt (neg_pos.mpr (Sp.m01neg h h0 h1))
  have n02 : (0:ℝ) ≤ -M02 h := le_of_lt (neg_pos.mpr (Sp.m02neg h h0 h1))
  have n12 : (0:ℝ) ≤ -M12 h := le_of_lt (neg_pos.mpr (Sp.m12neg h h0 h1))
  have A0 : (0:ℝ) ≤ 1 * pw h * (f0 h) ^ 2 * (du0 y h) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpw) (sq_nonneg _)) (sq_nonneg _)
  have A1 : (0:ℝ) ≤ 2 * pw h * (f1 h) ^ 2 * (du1 y h) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpw) (sq_nonneg _)) (sq_nonneg _)
  have A2 : (0:ℝ) ≤ 2 * pw h * (f2 h) ^ 2 * (du2 y h) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpw) (sq_nonneg _)) (sq_nonneg _)
  have B0 : (0:ℝ) ≤ (-M01 h) * f0 h * f1 h * (u0 y h - u1 y h) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg n01 hf0.le) hf1.le) (sq_nonneg _)
  have B1 : (0:ℝ) ≤ (-M02 h) * f0 h * f2 h * (u0 y h - u2 y h) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg n02 hf0.le) hf2.le) (sq_nonneg _)
  have B2 : (0:ℝ) ≤ (-M12 h) * f1 h * f2 h * (u1 y h - u2 y h) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg n12 hf1.le) hf2.le) (sq_nonneg _)
  simp only [R]
  linarith

theorem familyI_compact_identity091 (Sp : Suppliers091) (hy : Y091 y) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    (∫ t in a..b, E y t) = (∫ t in a..b, R y t) + (KWFamilyI091.S y b - KWFamilyI091.S y a) := by
  have hsub : uIcc a b ⊆ Ioo (0 : ℝ) 1 := by
    rw [uIcc_of_le hab]
    intro t ht
    exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  have hIE : IntervalIntegrable (fun t => E y t) volume a b :=
    ((contOn_E hy).mono hsub).intervalIntegrable
  have hIR : IntervalIntegrable (fun t => R y t) volume a b :=
    ((contOn_R Sp hy).mono hsub).intervalIntegrable
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun τ => KWFamilyI091.S y τ)
      ((fun τ => E y τ - R y τ) t) t := fun t ht => hasDerivAt_S Sp hy (hsub ht)
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hIE.sub hIR)
  rw [intervalIntegral.integral_sub hIE hIR] at key
  linarith

end KWFamilyI091
