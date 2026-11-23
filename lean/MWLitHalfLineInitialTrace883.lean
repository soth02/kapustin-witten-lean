import MWLitSpModeHalfLineExistence849
import MWLitModeSpectralResolution856
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open MWLitSpModeContract784
namespace MWLitHalfLineInitialTrace883
/-! Job mwlit-initialtrace-883-5fc7e9 (MW-LIT-D23-SPMODE-M4-HALFLINE-INITIAL-TRACE-883-Lean).
Written797 section 3 Lemma 3: evaluate the literal half-line equation at `t = T`; the finite
integral is over `Ioc T T = ∅`, the literal `PiPlusMode n` annihilates both negative spectral
kernels of the tail, and fixes `a` because `a` lies in its range. -/

open MWLitModeSpectralResolution856

theorem cast24_mul (P Q : Matrix (Fin 24) (Fin 24) ℚ) : cast24 (P * Q) = cast24 P * cast24 Q :=
  map_mul (Rat.castHom ℝ).mapMatrix P Q

theorem cast24_add (P Q : Matrix (Fin 24) (Fin 24) ℚ) : cast24 (P + Q) = cast24 P + cast24 Q :=
  map_add (Rat.castHom ℝ).mapMatrix P Q

theorem cast24_zero : cast24 (0 : Matrix (Fin 24) (Fin 24) ℚ) = 0 :=
  map_zero (Rat.castHom ℝ).mapMatrix

theorem slotMat_apply (B : Matrix (Fin 24) (Fin 24) ℝ) (v : ModeState) (s : Fin 2) :
    slotMat B v s = B.mulVec (v s) := rfl

theorem piPlusMode_apply_zero (n : Fin 3 → ℤ) (v : ModeState) :
    PiPlusMode n v 0 = (cast24 KWXprimeU0.PiCoord).mulVec (v 0) := rfl

theorem piPlusMode_apply_one (n : Fin 3 → ℤ) (v : ModeState) :
    PiPlusMode n v 1 = if n = 0 then 0 else (cast24 KWXprimeU0.PiCoord).mulVec (v 1) := by
  unfold PiPlusMode
  split_ifs <;> rfl

/-- ordered products of the positive projector with itself and the negative projectors (856). -/
theorem piCoord_mul_self : KWXprimeU0.PiCoord * KWXprimeU0.PiCoord = KWXprimeU0.PiCoord := by
  have h00 := spectral_product 0 0
  have h01 := spectral_product 0 1
  have h10 := spectral_product 1 0
  have h11 := spectral_product 1 1
  simp only [spectralProjector] at h00 h01 h10 h11
  norm_num at h00 h01 h10 h11
  rw [← positive_projection, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h00, h01, h10, h11,
    add_zero, zero_add]

theorem piCoord_mul_Em1 : KWXprimeU0.PiCoord * Em1coord = 0 := by
  have h02 : E1coord * Em1coord = 0 := (spectral_product 0 2).trans (if_neg (by decide))
  have h12 : E2coord * Em1coord = 0 := (spectral_product 1 2).trans (if_neg (by decide))
  rw [← positive_projection, Matrix.add_mul, h02, h12, add_zero]

theorem piCoord_mul_Em2 : KWXprimeU0.PiCoord * Em2coord = 0 := by
  have h03 : E1coord * Em2coord = 0 := (spectral_product 0 3).trans (if_neg (by decide))
  have h13 : E2coord * Em2coord = 0 := (spectral_product 1 3).trans (if_neg (by decide))
  rw [← positive_projection, Matrix.add_mul, h03, h13, add_zero]

theorem cast_piCoord_mul_expNegAMinus (tau : ℝ) :
    cast24 KWXprimeU0.PiCoord * expNegAMinus tau = 0 := by
  unfold expNegAMinus
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← cast24_mul, ← cast24_mul,
    piCoord_mul_Em1, piCoord_mul_Em2, cast24_zero, smul_zero, smul_zero, add_zero]

theorem expNegAPlus_zero : expNegAPlus 0 = cast24 KWXprimeU0.PiCoord := by
  unfold expNegAPlus
  rw [neg_zero, mul_zero, Real.exp_zero, one_smul, one_smul, ← cast24_add,
    positive_projection]

/-- the literal `PiPlusMode` (zero-mode sine slot erased) kills every negative tail kernel. -/
theorem piPlusMode_expNegAMinus (n : Fin 3 → ℤ) (tau : ℝ) (v : ModeState) :
    PiPlusMode n (slotMat (expNegAMinus tau) v) = 0 := by
  have hk (x : Fin 24 → ℝ) :
      (cast24 KWXprimeU0.PiCoord).mulVec ((expNegAMinus tau).mulVec x) = 0 := by
    rw [Matrix.mulVec_mulVec, cast_piCoord_mul_expNegAMinus, Matrix.zero_mulVec]
  funext s
  fin_cases s
  · show PiPlusMode n (slotMat (expNegAMinus tau) v) 0 = 0
    rw [piPlusMode_apply_zero, slotMat_apply, hk]
  · show PiPlusMode n (slotMat (expNegAMinus tau) v) 1 = 0
    rw [piPlusMode_apply_one, slotMat_apply, hk]
    split_ifs <;> rfl

/-- `PiPlusMode` fixes the positive initial term `slotMat (expNegAPlus 0) a` for `a ∈ EPlusSpace n`. -/
theorem piPlusMode_initial_term (n : Fin 3 → ℤ) (a : ModeState) (ha : a ∈ EPlusSpace n) :
    PiPlusMode n (slotMat (expNegAPlus 0) a) = a := by
  obtain ⟨b, rfl⟩ := ha
  have hP (x : Fin 24 → ℝ) :
      (cast24 KWXprimeU0.PiCoord).mulVec ((cast24 KWXprimeU0.PiCoord).mulVec
        ((cast24 KWXprimeU0.PiCoord).mulVec x)) = (cast24 KWXprimeU0.PiCoord).mulVec x := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← cast24_mul, ← cast24_mul, piCoord_mul_self,
      piCoord_mul_self]
  rw [expNegAPlus_zero]
  funext s
  fin_cases s
  · show PiPlusMode n (slotMat (cast24 KWXprimeU0.PiCoord) (PiPlusMode n b)) 0 = PiPlusMode n b 0
    simp only [piPlusMode_apply_zero, slotMat_apply]
    exact hP (b 0)
  · show PiPlusMode n (slotMat (cast24 KWXprimeU0.PiCoord) (PiPlusMode n b)) 1 = PiPlusMode n b 1
    simp only [piPlusMode_apply_one, slotMat_apply]
    split_ifs
    · rfl
    · exact hP (b 1)

/-- the projected tail integral vanishes; if the tail is not Bochner integrable its integral is
`0` by definition, otherwise the continuous linear map passes through the integral. -/
theorem piPlusMode_tail_integral (n : Fin 3 → ℤ) (t : ℝ) (F : ℝ → ModeState) :
    PiPlusMode n (∫ s in Ioi t, slotMat (expNegAMinus (t - s)) (F s)) = 0 := by
  by_cases hint : Integrable (fun s => slotMat (expNegAMinus (t - s)) (F s)) (volume.restrict (Ioi t))
  · rw [← ContinuousLinearMap.integral_comp_comm _ hint]
    simp_rw [piPlusMode_expNegAMinus]
    exact integral_zero _ _
  · rw [integral_undef hint, map_zero]

theorem homogeneous_halfLine_initial_trace
    (n : Fin 3 → ℤ) (T : ℝ) (hT : -Real.log 4 < T)
    (hSmall : 10 * Real.exp (-T) * ‖Hmode n‖ < (1 / 2 : ℝ))
    (U : BoundedContinuousFunction (Ici T) ModeState)
    (a : ModeState) (ha : a ∈ EPlusSpace n)
    (hU : IsHalfLineSolution n T (fun _ => 0) (extendIci T U) a) :
    PiPlusMode n (extendIci T U T) = a := by
  have h := hU T left_mem_Ici
  rw [sub_self, Ioc_self, Measure.restrict_empty, integral_zero_measure, add_zero] at h
  rw [h, map_sub, piPlusMode_initial_term n a ha, piPlusMode_tail_integral, sub_zero]

end MWLitHalfLineInitialTrace883
