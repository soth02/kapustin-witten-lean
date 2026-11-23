import MWLitModeTimeChange863
import MWLitModeSpectralResolution856
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
noncomputable section
namespace MWLitGermHalfLineRepresentation872
open Set Filter MeasureTheory intervalIntegral
open scoped Topology Matrix
open MWLitSpModeContract784

private theorem cast24_mul (P Q : Matrix (Fin 24) (Fin 24) ℚ) :
    cast24 (P * Q) = cast24 P * cast24 Q :=
  map_mul (Rat.castHom ℝ).mapMatrix P Q

private theorem slotMat_add (P Q : Matrix (Fin 24) (Fin 24) ℝ) (v : ModeState) :
    slotMat (P + Q) v = slotMat P v + slotMat Q v := by
  funext s
  exact Matrix.add_mulVec P Q (v s)

private theorem slotMat_mul (P Q : Matrix (Fin 24) (Fin 24) ℝ) (v : ModeState) :
    slotMat P (slotMat Q v) = slotMat (P * Q) v := by
  funext s
  exact Matrix.mulVec_mulVec (v s) P Q

private theorem slotMat_smul (c : ℝ) (P : Matrix (Fin 24) (Fin 24) ℝ) (v : ModeState) :
    slotMat (c • P) v = c • slotMat P v := by
  funext s
  exact Matrix.smul_mulVec_assoc c P (v s)

private theorem slotMat_expNegAPlus (tau : ℝ) (v : ModeState) :
    slotMat (expNegAPlus tau) v =
      Real.exp (-tau) • slotMat (cast24 E1coord) v +
        Real.exp (-2 * tau) • slotMat (cast24 E2coord) v := by
  unfold expNegAPlus
  rw [slotMat_add, slotMat_smul, slotMat_smul]

private theorem slotMat_expNegAMinus (tau : ℝ) (v : ModeState) :
    slotMat (expNegAMinus tau) v =
      Real.exp tau • slotMat (cast24 Em1coord) v +
        Real.exp (2 * tau) • slotMat (cast24 Em2coord) v := by
  unfold expNegAMinus
  rw [slotMat_add, slotMat_smul, slotMat_smul]

private theorem expNegAPlus_zero_apply (v : ModeState) :
    slotMat (expNegAPlus 0) v =
      slotMat (cast24 E1coord) v + slotMat (cast24 E2coord) v := by
  rw [slotMat_expNegAPlus, neg_zero, mul_zero, Real.exp_zero, one_smul, one_smul]

private theorem expNegAMinus_zero_apply (v : ModeState) :
    slotMat (expNegAMinus 0) v =
      slotMat (cast24 Em1coord) v + slotMat (cast24 Em2coord) v := by
  rw [slotMat_expNegAMinus, mul_zero, Real.exp_zero, one_smul, one_smul]

private theorem piPlusMode_eq_slotMat_of_admissible (n : Fin 3 → ℤ) (v : ModeState)
    (hv : n = 0 → v 1 = 0) :
    PiPlusMode n v = slotMat (cast24 KWXprimeU0.PiCoord) v := by
  funext s
  fin_cases s
  · rfl
  · by_cases hn : n = 0
    · change (if n = 0 then (0 : ModeState →ₗ[ℝ] Fin 24 → ℝ)
        else Matrix.toLin' (cast24 KWXprimeU0.PiCoord) ∘ₗ LinearMap.proj 1) v =
        (cast24 KWXprimeU0.PiCoord).mulVec (v 1)
      rw [if_pos hn, LinearMap.zero_apply, hv hn, Matrix.mulVec_zero]
    · change (if n = 0 then (0 : ModeState →ₗ[ℝ] Fin 24 → ℝ)
        else Matrix.toLin' (cast24 KWXprimeU0.PiCoord) ∘ₗ LinearMap.proj 1) v =
        (cast24 KWXprimeU0.PiCoord).mulVec (v 1)
      rw [if_neg hn]
      rfl

private theorem expNegAPlus_mul_piCoord (tau : ℝ) :
    expNegAPlus tau * cast24 KWXprimeU0.PiCoord = expNegAPlus tau := by
  have h00 : E1coord * E1coord = E1coord := by
    simpa [MWLitModeSpectralResolution856.spectralProjector] using
      MWLitModeSpectralResolution856.spectral_product 0 0
  have h01 : E1coord * E2coord = 0 := by
    simpa [MWLitModeSpectralResolution856.spectralProjector] using
      MWLitModeSpectralResolution856.spectral_product 0 1
  have h10 : E2coord * E1coord = 0 := by
    simpa [MWLitModeSpectralResolution856.spectralProjector] using
      MWLitModeSpectralResolution856.spectral_product 1 0
  have h11 : E2coord * E2coord = E2coord := by
    simpa [MWLitModeSpectralResolution856.spectralProjector] using
      MWLitModeSpectralResolution856.spectral_product 1 1
  have hE1 : cast24 E1coord * cast24 KWXprimeU0.PiCoord = cast24 E1coord := by
    rw [← cast24_mul, ← MWLitModeSpectralResolution856.positive_projection,
      mul_add, h00, h01, add_zero]
  have hE2 : cast24 E2coord * cast24 KWXprimeU0.PiCoord = cast24 E2coord := by
    rw [← cast24_mul, ← MWLitModeSpectralResolution856.positive_projection,
      mul_add, h10, h11, zero_add]
  unfold expNegAPlus
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, hE1, hE2]

private theorem slotMat_expNegAPlus_piPlusMode (n : Fin 3 → ℤ) (tau : ℝ) (v : ModeState)
    (hv : n = 0 → v 1 = 0) :
    slotMat (expNegAPlus tau) (PiPlusMode n v) = slotMat (expNegAPlus tau) v := by
  rw [piPlusMode_eq_slotMat_of_admissible n v hv, slotMat_mul, expNegAPlus_mul_piCoord]

private theorem hasDerivAt_spectral_weighted (n : Fin 3 → ℤ) (w : GermSpace n)
    (i : Fin 4) (t s : ℝ) (hs : -Real.log 4 < s) :
    let lam : ℝ := (MWLitModeSpectralResolution856.spectralEigenvalue i : ℝ)
    let P : ModeState →L[ℝ] ModeState :=
      slotMat (cast24 (MWLitModeSpectralResolution856.spectralProjector i))
    HasDerivAt
      (fun r : ℝ => Real.exp (-lam * (t - r)) • P (w.val (Real.exp (-r))))
      (Real.exp (-lam * (t - s)) •
        P (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) s := by
  intro lam P
  have hd_lin : HasDerivAt (fun r : ℝ => -lam * (t - r)) lam s := by
    have h1 : HasDerivAt (fun r : ℝ => t - r) (0 - 1) s :=
      (hasDerivAt_const s t).sub (hasDerivAt_id s)
    exact (h1.const_mul (-lam)).congr_deriv (by ring)
  have hd_exp : HasDerivAt (fun r : ℝ => Real.exp (-lam * (t - r)))
      (lam * Real.exp (-lam * (t - s))) s :=
    hd_lin.exp.congr_deriv (by ring)
  have hd_w : HasDerivAt (fun r : ℝ => w.val (Real.exp (-r)))
      (-(Amode (w.val (Real.exp (-s)))) -
        Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))) s :=
    MWLitModeTimeChange863.germ_exp_pullback_derivative n w s hs
  have hP_amode : P (Amode (w.val (Real.exp (-s)))) =
      lam • P (w.val (Real.exp (-s))) :=
    (MWLitModeSpectralResolution856.amode_spectral_slot i (w.val (Real.exp (-s)))).2
  have hd_P : HasDerivAt (fun r : ℝ => P (w.val (Real.exp (-r))))
      (-(lam • P (w.val (Real.exp (-s)))) +
        P (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) s := by
    refine (P.hasFDerivAt.comp_hasDerivAt s hd_w).congr_deriv ?_
    rw [sub_eq_add_neg, map_add, map_neg, hP_amode]
  refine (hd_exp.smul hd_P).congr_deriv ?_
  rw [smul_add, smul_neg, smul_smul, mul_comm (Real.exp (-lam * (t - s))) lam]
  abel

private theorem hasDerivAt_expNegAPlus_pullback (n : Fin 3 → ℤ) (w : GermSpace n)
    (t s : ℝ) (hs : -Real.log 4 < s) :
    HasDerivAt
      (fun r : ℝ => slotMat (expNegAPlus (t - r)) (w.val (Real.exp (-r))))
      (slotMat (expNegAPlus (t - s))
        (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) s := by
  have h0 : HasDerivAt
      (fun r : ℝ => Real.exp (-(t - r)) • slotMat (cast24 E1coord) (w.val (Real.exp (-r))))
      (Real.exp (-(t - s)) •
        slotMat (cast24 E1coord) (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) s := by
    simpa [MWLitModeSpectralResolution856.spectralEigenvalue,
      MWLitModeSpectralResolution856.spectralProjector] using
      hasDerivAt_spectral_weighted n w 0 t s hs
  have h1 : HasDerivAt
      (fun r : ℝ => Real.exp (-2 * (t - r)) • slotMat (cast24 E2coord) (w.val (Real.exp (-r))))
      (Real.exp (-2 * (t - s)) •
        slotMat (cast24 E2coord) (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) s := by
    simpa [MWLitModeSpectralResolution856.spectralEigenvalue,
      MWLitModeSpectralResolution856.spectralProjector] using
      hasDerivAt_spectral_weighted n w 1 t s hs
  have hadd := h0.add h1
  refine (hadd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Eventually.of_forall (fun r => slotMat_expNegAPlus (t - r) (w.val (Real.exp (-r))))
  · exact (slotMat_expNegAPlus (t - s)
      (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))).symm

private theorem hasDerivAt_expNegAMinus_pullback (n : Fin 3 → ℤ) (w : GermSpace n)
    (t s : ℝ) (hs : -Real.log 4 < s) :
    HasDerivAt
      (fun r : ℝ => slotMat (expNegAMinus (t - r)) (w.val (Real.exp (-r))))
      (slotMat (expNegAMinus (t - s))
        (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) s := by
  have h2 : HasDerivAt
      (fun r : ℝ => Real.exp (t - r) • slotMat (cast24 Em1coord) (w.val (Real.exp (-r))))
      (Real.exp (t - s) •
        slotMat (cast24 Em1coord) (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) s := by
    simpa [MWLitModeSpectralResolution856.spectralEigenvalue,
      MWLitModeSpectralResolution856.spectralProjector] using
      hasDerivAt_spectral_weighted n w 2 t s hs
  have h3 : HasDerivAt
      (fun r : ℝ => Real.exp (2 * (t - r)) • slotMat (cast24 Em2coord) (w.val (Real.exp (-r))))
      (Real.exp (2 * (t - s)) •
        slotMat (cast24 Em2coord) (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) s := by
    simpa [MWLitModeSpectralResolution856.spectralEigenvalue,
      MWLitModeSpectralResolution856.spectralProjector] using
      hasDerivAt_spectral_weighted n w 3 t s hs
  have hadd := h2.add h3
  refine (hadd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Eventually.of_forall (fun r => slotMat_expNegAMinus (t - r) (w.val (Real.exp (-r))))
  · exact (slotMat_expNegAMinus (t - s)
      (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))).symm

private theorem continuousOn_pullback (n : Fin 3 → ℤ) (w : GermSpace n)
    (S : Set ℝ) (hS : ∀ s ∈ S, -Real.log 4 < s) :
    ContinuousOn (fun s : ℝ => w.val (Real.exp (-s))) S := by
  intro s hs
  exact (MWLitModeTimeChange863.germ_exp_pullback_derivative n w s (hS s hs)).continuousAt.continuousWithinAt

private theorem continuousOn_forcing (n : Fin 3 → ℤ) (w : GermSpace n)
    (S : Set ℝ) (hS : ∀ s ∈ S, -Real.log 4 < s) :
    ContinuousOn (fun s : ℝ => -(Real.exp (-s) • Hmode n (w.val (Real.exp (-s))))) S := by
  have hw := continuousOn_pullback n w S hS
  have hexp : ContinuousOn (fun s : ℝ => Real.exp (-s)) S :=
    (Real.continuous_exp.comp continuous_neg).continuousOn
  exact (hexp.smul ((Hmode n).continuous.comp_continuousOn hw)).neg

private theorem continuousOn_expNegAPlus_forcing (n : Fin 3 → ℤ) (w : GermSpace n)
    (t : ℝ) (S : Set ℝ) (hS : ∀ s ∈ S, -Real.log 4 < s) :
    ContinuousOn
      (fun s : ℝ => slotMat (expNegAPlus (t - s))
        (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) S := by
  have hf := continuousOn_forcing n w S hS
  have hexp1 : ContinuousOn (fun s : ℝ => Real.exp (-(t - s))) S :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn
  have hexp2 : ContinuousOn (fun s : ℝ => Real.exp (-2 * (t - s))) S :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have h1 := hexp1.smul ((slotMat (cast24 E1coord)).continuous.comp_continuousOn hf)
  have h2 := hexp2.smul ((slotMat (cast24 E2coord)).continuous.comp_continuousOn hf)
  exact (h1.add h2).congr (fun s _ =>
    slotMat_expNegAPlus (t - s) (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s))))))

private theorem continuousOn_expNegAMinus_forcing (n : Fin 3 → ℤ) (w : GermSpace n)
    (t : ℝ) (S : Set ℝ) (hS : ∀ s ∈ S, -Real.log 4 < s) :
    ContinuousOn
      (fun s : ℝ => slotMat (expNegAMinus (t - s))
        (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) S := by
  have hf := continuousOn_forcing n w S hS
  have hexp1 : ContinuousOn (fun s : ℝ => Real.exp (t - s)) S :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id)).continuousOn
  have hexp2 : ContinuousOn (fun s : ℝ => Real.exp (2 * (t - s))) S :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have h1 := hexp1.smul ((slotMat (cast24 Em1coord)).continuous.comp_continuousOn hf)
  have h2 := hexp2.smul ((slotMat (cast24 Em2coord)).continuous.comp_continuousOn hf)
  exact (h1.add h2).congr (fun s _ =>
    slotMat_expNegAMinus (t - s) (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s))))))

private theorem integral_Ioc_expNegAPlus_forcing (n : Fin 3 → ℤ) (w : GermSpace n)
    (T t : ℝ) (hT : -Real.log 4 < T) (ht : T ≤ t) :
    (∫ s in Ioc T t, slotMat (expNegAPlus (t - s))
      (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) =
      (slotMat (cast24 E1coord) (w.val (Real.exp (-t))) +
        slotMat (cast24 E2coord) (w.val (Real.exp (-t)))) -
      slotMat (expNegAPlus (t - T)) (w.val (Real.exp (-T))) := by
  have huIcc : ∀ s ∈ uIcc T t, -Real.log 4 < s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact lt_of_lt_of_le hT hs.1
  have hderiv : ∀ s ∈ uIcc T t,
      HasDerivAt
        (fun r : ℝ => slotMat (expNegAPlus (t - r)) (w.val (Real.exp (-r))))
        (slotMat (expNegAPlus (t - s))
          (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) s :=
    fun s hs => hasDerivAt_expNegAPlus_pullback n w t s (huIcc s hs)
  have hint : IntervalIntegrable
      (fun s : ℝ => slotMat (expNegAPlus (t - s))
        (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) volume T t :=
    (continuousOn_expNegAPlus_forcing n w t (uIcc T t) huIcc).intervalIntegrable
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    sub_self, expNegAPlus_zero_apply]

private theorem integrableOn_Ioi_expNegAMinus_forcing (n : Fin 3 → ℤ) (w : GermSpace n)
    (t : ℝ) (ht : -Real.log 4 < t) :
    IntegrableOn
      (fun s : ℝ => slotMat (expNegAMinus (t - s))
        (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) (Ioi t) := by
  have hw : IsHomogeneousModeSolution n w.val :=
    (MWLitModeSolutionSubmodule856.mem_germSpace_iff n w.val).mp w.property
  rcases hw.2.2.2.2 with ⟨B, hB⟩
  let C : ℝ := max B 0
  have hC : 0 ≤ C := le_max_right B 0
  let P1 : ModeState →L[ℝ] ModeState := slotMat (cast24 Em1coord)
  let P2 : ModeState →L[ℝ] ModeState := slotMat (cast24 Em2coord)
  let K : ℝ := (‖P1‖ + ‖P2‖) * (‖Hmode n‖ * C)
  have hIoi : ∀ s ∈ Ioi t, -Real.log 4 < s := fun s hs => lt_trans ht hs
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ => slotMat (expNegAMinus (t - s))
        (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s))))))
      (volume.restrict (Ioi t)) :=
    (continuousOn_expNegAMinus_forcing n w t (Ioi t) hIoi).aestronglyMeasurable measurableSet_Ioi
  have hint_exp : IntegrableOn (fun s : ℝ => K * Real.exp (-s)) (Ioi t) :=
    (integrableOn_exp_neg_Ioi t).const_mul K
  refine hint_exp.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs_gt : -Real.log 4 < s := lt_trans ht hs
  have h_neg : -s < Real.log 4 := by linarith
  have hexp_mem : Real.exp (-s) ∈ Ioo (0 : ℝ) 4 :=
    ⟨Real.exp_pos (-s), (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)).mp h_neg⟩
  have hw_le : ‖w.val (Real.exp (-s))‖ ≤ C :=
    le_trans (hB _ hexp_mem) (le_max_left B 0)
  let fs : ModeState := -(Real.exp (-s) • Hmode n (w.val (Real.exp (-s))))
  have hfs_le : ‖fs‖ ≤ (‖Hmode n‖ * C) * Real.exp (-s) := by
    change ‖-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s))))‖ ≤ _
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos (-s)).le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos (-s)).le
    exact ((Hmode n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hw_le (norm_nonneg (Hmode n)))
  have hfs_nonneg : 0 ≤ (‖Hmode n‖ * C) * Real.exp (-s) :=
    le_trans (norm_nonneg fs) hfs_le
  have hexp1_le : Real.exp (t - s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [show t < s from hs])
  have hexp2_le : Real.exp (2 * (t - s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [show t < s from hs])
  have hP1_le : ‖Real.exp (t - s) • P1 fs‖ ≤ ‖P1‖ * ((‖Hmode n‖ * C) * Real.exp (-s)) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (t - s) * ‖P1 fs‖
      _ ≤ 1 * ‖P1 fs‖ := mul_le_mul_of_nonneg_right hexp1_le (norm_nonneg _)
      _ = ‖P1 fs‖ := one_mul _
      _ ≤ ‖P1‖ * ‖fs‖ := P1.le_opNorm fs
      _ ≤ ‖P1‖ * ((‖Hmode n‖ * C) * Real.exp (-s)) :=
        mul_le_mul_of_nonneg_left hfs_le (norm_nonneg P1)
  have hP2_le : ‖Real.exp (2 * (t - s)) • P2 fs‖ ≤ ‖P2‖ * ((‖Hmode n‖ * C) * Real.exp (-s)) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (2 * (t - s)) * ‖P2 fs‖
      _ ≤ 1 * ‖P2 fs‖ := mul_le_mul_of_nonneg_right hexp2_le (norm_nonneg _)
      _ = ‖P2 fs‖ := one_mul _
      _ ≤ ‖P2‖ * ‖fs‖ := P2.le_opNorm fs
      _ ≤ ‖P2‖ * ((‖Hmode n‖ * C) * Real.exp (-s)) :=
        mul_le_mul_of_nonneg_left hfs_le (norm_nonneg P2)
  rw [slotMat_expNegAMinus (t - s) fs]
  calc ‖Real.exp (t - s) • P1 fs + Real.exp (2 * (t - s)) • P2 fs‖
    _ ≤ ‖Real.exp (t - s) • P1 fs‖ + ‖Real.exp (2 * (t - s)) • P2 fs‖ := norm_add_le _ _
    _ ≤ ‖P1‖ * ((‖Hmode n‖ * C) * Real.exp (-s)) +
          ‖P2‖ * ((‖Hmode n‖ * C) * Real.exp (-s)) := add_le_add hP1_le hP2_le
    _ = K * Real.exp (-s) := by dsimp [K]; ring

private theorem tendsto_expNegAMinus_pullback_atTop (n : Fin 3 → ℤ) (w : GermSpace n)
    (t : ℝ) (ht : -Real.log 4 < t) :
    Tendsto (fun s : ℝ => slotMat (expNegAMinus (t - s)) (w.val (Real.exp (-s))))
      atTop (𝓝 0) := by
  have hw : IsHomogeneousModeSolution n w.val :=
    (MWLitModeSolutionSubmodule856.mem_germSpace_iff n w.val).mp w.property
  rcases hw.2.2.2.2 with ⟨B, hB⟩
  let C : ℝ := max B 0
  let P1 : ModeState →L[ℝ] ModeState := slotMat (cast24 Em1coord)
  let P2 : ModeState →L[ℝ] ModeState := slotMat (cast24 Em2coord)
  let K : ℝ := (‖P1‖ * C + ‖P2‖ * C) * Real.exp t
  have hbound : ∀ᶠ s : ℝ in atTop,
      ‖slotMat (expNegAMinus (t - s)) (w.val (Real.exp (-s)))‖ ≤ K * Real.exp (-s) := by
    filter_upwards [Ici_mem_atTop t] with s (hs : t ≤ s)
    have hs_gt : -Real.log 4 < s := lt_of_lt_of_le ht hs
    have h_neg : -s < Real.log 4 := by linarith
    have hexp_mem : Real.exp (-s) ∈ Ioo (0 : ℝ) 4 :=
      ⟨Real.exp_pos (-s), (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)).mp h_neg⟩
    have hw_le : ‖w.val (Real.exp (-s))‖ ≤ C :=
      le_trans (hB _ hexp_mem) (le_max_left B 0)
    let ws : ModeState := w.val (Real.exp (-s))
    have hexp_split : Real.exp (t - s) = Real.exp t * Real.exp (-s) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have hexp2_le : Real.exp (2 * (t - s)) ≤ Real.exp (t - s) :=
      Real.exp_le_exp.mpr (by linarith)
    have hP1_le : ‖Real.exp (t - s) • P1 ws‖ ≤ Real.exp (t - s) * (‖P1‖ * C) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact (P1.le_opNorm ws).trans (mul_le_mul_of_nonneg_left hw_le (norm_nonneg P1))
    have hP2_le : ‖Real.exp (2 * (t - s)) • P2 ws‖ ≤ Real.exp (t - s) * (‖P2‖ * C) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (2 * (t - s)) * ‖P2 ws‖
        _ ≤ Real.exp (t - s) * ‖P2 ws‖ :=
          mul_le_mul_of_nonneg_right hexp2_le (norm_nonneg _)
        _ ≤ Real.exp (t - s) * (‖P2‖ * C) :=
          mul_le_mul_of_nonneg_left
            ((P2.le_opNorm ws).trans (mul_le_mul_of_nonneg_left hw_le (norm_nonneg P2)))
            (Real.exp_pos _).le
    rw [slotMat_expNegAMinus (t - s) ws]
    calc ‖Real.exp (t - s) • P1 ws + Real.exp (2 * (t - s)) • P2 ws‖
      _ ≤ ‖Real.exp (t - s) • P1 ws‖ + ‖Real.exp (2 * (t - s)) • P2 ws‖ := norm_add_le _ _
      _ ≤ Real.exp (t - s) * (‖P1‖ * C) + Real.exp (t - s) * (‖P2‖ * C) :=
        add_le_add hP1_le hP2_le
      _ = K * Real.exp (-s) := by rw [hexp_split]; dsimp [K]; ring
  have hlim_exp : Tendsto (fun s : ℝ => K * Real.exp (-s)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa [mul_zero] using h0.const_mul K
  rw [NormedAddCommGroup.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [hbound, hlim_exp.eventually (gt_mem_nhds hε)] with s hs1 hs2
  exact lt_of_le_of_lt hs1 hs2

private theorem integral_Ioi_expNegAMinus_forcing (n : Fin 3 → ℤ) (w : GermSpace n)
    (t : ℝ) (ht : -Real.log 4 < t) :
    (∫ s in Ioi t, slotMat (expNegAMinus (t - s))
      (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) =
      -(slotMat (cast24 Em1coord) (w.val (Real.exp (-t))) +
        slotMat (cast24 Em2coord) (w.val (Real.exp (-t)))) := by
  have hderiv : ∀ s ∈ Ici t,
      HasDerivAt
        (fun r : ℝ => slotMat (expNegAMinus (t - r)) (w.val (Real.exp (-r))))
        (slotMat (expNegAMinus (t - s))
          (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) s :=
    fun s (hs : t ≤ s) => hasDerivAt_expNegAMinus_pullback n w t s (lt_of_lt_of_le ht hs)
  have hint := integrableOn_Ioi_expNegAMinus_forcing n w t ht
  have htend := tendsto_expNegAMinus_pullback_atTop n w t ht
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend,
    zero_sub, sub_self, expNegAMinus_zero_apply]

theorem germ_halfLine_representation (n : Fin 3 → ℤ) (w : GermSpace n)
    (T : ℝ) (hT : -Real.log 4 < T) :
    ∃ U : BoundedContinuousFunction (Ici T) ModeState,
      (∀ t : Ici T, U t = w.val (Real.exp (-t.val))) ∧
      IsHalfLineSolution n T (fun _ => 0) (extendIci T U)
        (PiPlusMode n (w.val (Real.exp (-T)))) := by
  rcases MWLitModeTimeChange863.germ_exp_bounded_continuous n w T hT with ⟨U, hU⟩
  refine ⟨U, hU, ?_⟩
  have hw : IsHomogeneousModeSolution n w.val :=
    (MWLitModeSolutionSubmodule856.mem_germSpace_iff n w.val).mp w.property
  intro t (ht : T ≤ t)
  have ht_gt : -Real.log 4 < t := lt_of_lt_of_le hT ht
  have hext (s : ℝ) (hs : s ∈ Ici T) : extendIci T U s = w.val (Real.exp (-s)) := by
    unfold extendIci
    rw [dif_pos hs]
    exact hU ⟨s, hs⟩
  have hrhs (s : ℝ) (hs : s ∈ Ici T) :
      halfLineRHS n (fun _ => 0) (extendIci T U) s =
        -(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))) := by
    unfold halfLineRHS
    rw [add_zero, hext s hs]
  have hIoc_congr :
      (∫ s in Ioc T t, slotMat (expNegAPlus (t - s))
        (halfLineRHS n (fun _ => 0) (extendIci T U) s)) =
      (∫ s in Ioc T t, slotMat (expNegAPlus (t - s))
        (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    dsimp only
    rw [hrhs s (le_of_lt hs.1)]
  have hIoi_congr :
      (∫ s in Ioi t, slotMat (expNegAMinus (t - s))
        (halfLineRHS n (fun _ => 0) (extendIci T U) s)) =
      (∫ s in Ioi t, slotMat (expNegAMinus (t - s))
        (-(Real.exp (-s) • Hmode n (w.val (Real.exp (-s)))))) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun s (hs : t < s) => ?_)
    dsimp only
    rw [hrhs s (le_trans ht (le_of_lt hs))]
  have hinit :
      slotMat (expNegAPlus (t - T)) (PiPlusMode n (w.val (Real.exp (-T)))) =
        slotMat (expNegAPlus (t - T)) (w.val (Real.exp (-T))) :=
    slotMat_expNegAPlus_piPlusMode n (t - T) (w.val (Real.exp (-T)))
      (fun hn => hw.1 hn (Real.exp (-T)))
  rw [hext t ht, hinit, hIoc_congr, hIoi_congr,
    integral_Ioc_expNegAPlus_forcing n w T t hT ht,
    integral_Ioi_expNegAMinus_forcing n w t ht_gt]
  calc w.val (Real.exp (-t))
    _ = slotMat (cast24 E1coord) (w.val (Real.exp (-t))) +
          slotMat (cast24 E2coord) (w.val (Real.exp (-t))) +
          slotMat (cast24 Em1coord) (w.val (Real.exp (-t))) +
          slotMat (cast24 Em2coord) (w.val (Real.exp (-t))) :=
      (MWLitModeSpectralResolution856.slot_resolution (w.val (Real.exp (-t)))).symm
    _ = slotMat (expNegAPlus (t - T)) (w.val (Real.exp (-T))) +
          ((slotMat (cast24 E1coord) (w.val (Real.exp (-t))) +
            slotMat (cast24 E2coord) (w.val (Real.exp (-t)))) -
            slotMat (expNegAPlus (t - T)) (w.val (Real.exp (-T)))) -
          -(slotMat (cast24 Em1coord) (w.val (Real.exp (-t))) +
            slotMat (cast24 Em2coord) (w.val (Real.exp (-t)))) := by
      abel

end MWLitGermHalfLineRepresentation872
