import MWLitSpModeHalfLineExistence849
import MWLitModeSpectralResolution856
import MWLitModeTimeChange863
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Job mwlit-halflineode-881-fd3439 (MW-LIT-D23-SPMODE-M4-HALFLINE-SOLUTION-ODE-881-Lean).
Reverse direction of Written797 Lemma 5(a): the actual zero-forcing half-line integral
solution of `IsHalfLineSolution` satisfies the homogeneous ODE `u' = -A u - e^{-t} H_n u`
at every interior point `t > T`. Route: 849 primitive decomposition, Banach-valued FTC,
856 slotwise eigenrelations and resolution. No contract784 theorem stub is used. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open MWLitSpModeContract784
namespace MWLitHalfLineHomogeneousODE881
open MWLitSpModeHalfLineExistence849 MWLitModeSpectralResolution856

/-! ## 1. Slotwise eigenrelations from accepted 856 -/

theorem amode_E1 (v : ModeState) :
    Amode (slotMat (cast24 E1coord) v) = slotMat (cast24 E1coord) v := by
  have h := (amode_spectral_slot 0 v).1
  have he : ((spectralEigenvalue 0 : ℚ) : ℝ) = 1 := by norm_num [spectralEigenvalue]
  rw [he, one_smul] at h
  exact h

theorem amode_E2 (v : ModeState) :
    Amode (slotMat (cast24 E2coord) v) = (2 : ℝ) • slotMat (cast24 E2coord) v := by
  have h := (amode_spectral_slot 1 v).1
  have he : ((spectralEigenvalue 1 : ℚ) : ℝ) = 2 := by norm_num [spectralEigenvalue]
  rw [he] at h
  exact h

theorem amode_Em1 (v : ModeState) :
    Amode (slotMat (cast24 Em1coord) v) = (-1 : ℝ) • slotMat (cast24 Em1coord) v := by
  have h := (amode_spectral_slot 2 v).1
  have he : ((spectralEigenvalue 2 : ℚ) : ℝ) = -1 := by
    rw [show spectralEigenvalue 2 = -1 from rfl]; norm_num
  rw [he] at h
  exact h

theorem amode_Em2 (v : ModeState) :
    Amode (slotMat (cast24 Em2coord) v) = (-2 : ℝ) • slotMat (cast24 Em2coord) v := by
  have h := (amode_spectral_slot 3 v).1
  have he : ((spectralEigenvalue 3 : ℚ) : ℝ) = -2 := by
    rw [show spectralEigenvalue 3 = -2 from rfl]; norm_num
  rw [he] at h
  exact h

/-! ## 2. Calculus helpers: FTC on `Ici T`, exponential products, commuting `Amode` -/

theorem hasDerivAt_primitive {H : ℝ → ModeState} {T t : ℝ} (hH : ContinuousOn H (Ici T))
    (ht : T < t) : HasDerivAt (fun r => ∫ s in T..r, H s) (H t) t := by
  have hc : ContinuousAt H t := hH.continuousAt (Ici_mem_nhds ht)
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ hc
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.le]
    exact hH.mono Icc_subset_Ici_self
  · exact (hH.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht

theorem hasDerivAt_exp_smul {f : ℝ → ℝ} {f' : ℝ} {I : ℝ → ModeState} {I' : ModeState} {t : ℝ}
    (hf : HasDerivAt f f' t) (hI : HasDerivAt I I' t) :
    HasDerivAt (fun r => Real.exp (f r) • I r)
      (Real.exp (f t) • I' + (Real.exp (f t) * f') • I t) t :=
  hf.exp.smul hI

theorem amode_intervalIntegral {H : ℝ → ModeState} {T t c : ℝ} (hH : ContinuousOn H (Ici T))
    (ht : T ≤ t) (hA : ∀ s, Amode (H s) = c • H s) :
    Amode (∫ s in T..t, H s) = c • ∫ s in T..t, H s := by
  have hint : IntervalIntegrable H volume T t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact hH.mono Icc_subset_Ici_self
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm Amode hint, ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr (fun s _ => hA s)

theorem amode_integral_Ioi {H : ℝ → ModeState} {T c : ℝ} (hH : IntegrableOn H (Ioi T))
    (hA : ∀ s, Amode (H s) = c • H s) :
    Amode (∫ s in Ioi T, H s) = c • ∫ s in Ioi T, H s := by
  rw [← ContinuousLinearMap.integral_comp_comm Amode hH, ← integral_smul]
  exact integral_congr_ae (Eventually.of_forall (fun s => hA s))

theorem amode_p1Int (F : ℝ → ModeState) (s : ℝ) : Amode (p1Int F s) = (1 : ℝ) • p1Int F s := by
  unfold p1Int; rw [map_smul, amode_E1, one_smul]

theorem amode_p2Int (F : ℝ → ModeState) (s : ℝ) : Amode (p2Int F s) = (2 : ℝ) • p2Int F s := by
  unfold p2Int; rw [map_smul, amode_E2, smul_comm]

theorem amode_q1Int (F : ℝ → ModeState) (s : ℝ) : Amode (q1Int F s) = (-1 : ℝ) • q1Int F s := by
  unfold q1Int; rw [map_smul, amode_Em1, smul_comm]

theorem amode_q2Int (F : ℝ → ModeState) (s : ℝ) : Amode (q2Int F s) = (-2 : ℝ) • q2Int F s := by
  unfold q2Int; rw [map_smul, amode_Em2, smul_comm]

theorem exp_smul_p1Int (F : ℝ → ModeState) (t : ℝ) :
    Real.exp (-t) • p1Int F t = slotMat (cast24 E1coord) (F t) := by
  unfold p1Int; rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

theorem exp_smul_p2Int (F : ℝ → ModeState) (t : ℝ) :
    Real.exp (-2 * t) • p2Int F t = slotMat (cast24 E2coord) (F t) := by
  unfold p2Int
  rw [smul_smul, ← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero, one_smul]

theorem exp_smul_q1Int (F : ℝ → ModeState) (t : ℝ) :
    Real.exp t • q1Int F t = slotMat (cast24 Em1coord) (F t) := by
  unfold q1Int; rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem exp_smul_q2Int (F : ℝ → ModeState) (t : ℝ) :
    Real.exp (2 * t) • q2Int F t = slotMat (cast24 Em2coord) (F t) := by
  unfold q2Int
  rw [smul_smul, ← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero, one_smul]

/-! ## 3. The homogeneous half-line ODE (reverse of Written797 Lemma 5(a)) -/

theorem homogeneous_halfLine_hasDerivAt
    (n : Fin 3 → ℤ) (T : ℝ) (hT : -Real.log 4 < T)
    (hSmall : 10 * Real.exp (-T) * ‖Hmode n‖ < (1 / 2 : ℝ))
    (U : BoundedContinuousFunction (Ici T) ModeState)
    (a : ModeState) (ha : a ∈ EPlusSpace n)
    (hU : IsHalfLineSolution n T (fun _ => 0) (extendIci T U) a) :
    ∀ t ∈ Ioi T, HasDerivAt (extendIci T U)
      (-(Amode (extendIci T U t)) -
        Real.exp (-t) • Hmode n (extendIci T U t)) t := by
  intro t ht
  have ht' : T < t := ht
  set u := extendIci T U with hu_def
  set F := halfLineRHS n (fun _ => 0) u with hF_def
  have hFc : ContinuousOn F (Ici T) :=
    continuousOn_halfLineRHS n T (fun _ => 0) continuousOn_const U
  have hFb : ∀ s ∈ Ici T, ‖F s‖ ≤ Real.exp (-T) * (‖Hmode n‖ * ‖U‖) := by
    intro s hs
    have h1 := norm_halfLineRHS_le n (fun _ => 0) u (T := T) (s := s) hs
    have h2 := norm_extendIci_le T U s
    simp only [norm_zero, add_zero] at h1
    calc ‖F s‖ ≤ Real.exp (-T) * (‖Hmode n‖ * ‖u s‖) := h1
      _ ≤ Real.exp (-T) * (‖Hmode n‖ * ‖U‖) := by gcongr
  set C1 := ∫ s in Ioi T, q1Int F s with hC1
  set C2 := ∫ s in Ioi T, q2Int F s with hC2
  set G : ℝ → ModeState := fun r =>
    (Real.exp (-(r - T)) • slotMat (cast24 E1coord) a +
        Real.exp (-2 * (r - T)) • slotMat (cast24 E2coord) a)
      + (Real.exp (-r) • (∫ s in T..r, p1Int F s) +
          Real.exp (-2 * r) • (∫ s in T..r, p2Int F s))
      - (Real.exp r • (C1 - ∫ s in T..r, q1Int F s) +
          Real.exp (2 * r) • (C2 - ∫ s in T..r, q2Int F s)) with hG_def
  -- the integral equation in primitive form on `Ici T`
  have hEq : ∀ r ∈ Ici T, u r = G r := by
    intro r hr
    have hr' : T ≤ r := hr
    rw [hU r hr, integral_kPlus_eq hFc, integral_kMinus_eq hr' hFc hFb,
      MWLitSpModeHalfLineLean797.kPlus_apply]
    simp only [hG_def, intervalIntegral.integral_of_le hr']
    rfl
  -- derivative of the primitive form at the interior point `t`
  have d1 : HasDerivAt (fun r => Real.exp (-(r - T)) • slotMat (cast24 E1coord) a)
      (Real.exp (-(t - T)) • (0 : ModeState) + (Real.exp (-(t - T)) * -1) •
        slotMat (cast24 E1coord) a) t :=
    hasDerivAt_exp_smul ((hasDerivAt_id' t).sub_const T).neg (hasDerivAt_const t _)
  have d2 : HasDerivAt (fun r => Real.exp (-2 * (r - T)) • slotMat (cast24 E2coord) a)
      (Real.exp (-2 * (t - T)) • (0 : ModeState) + (Real.exp (-2 * (t - T)) * (-2 * 1)) •
        slotMat (cast24 E2coord) a) t :=
    hasDerivAt_exp_smul (((hasDerivAt_id' t).sub_const T).const_mul (-2)) (hasDerivAt_const t _)
  have d3 : HasDerivAt (fun r => Real.exp (-r) • (∫ s in T..r, p1Int F s))
      (Real.exp (-t) • p1Int F t + (Real.exp (-t) * -1) • (∫ s in T..t, p1Int F s)) t :=
    hasDerivAt_exp_smul (hasDerivAt_id' t).neg (hasDerivAt_primitive (continuousOn_p1Int hFc) ht')
  have d4 : HasDerivAt (fun r => Real.exp (-2 * r) • (∫ s in T..r, p2Int F s))
      (Real.exp (-2 * t) • p2Int F t + (Real.exp (-2 * t) * (-2 * 1)) •
        (∫ s in T..t, p2Int F s)) t :=
    hasDerivAt_exp_smul ((hasDerivAt_id' t).const_mul (-2))
      (hasDerivAt_primitive (continuousOn_p2Int hFc) ht')
  have d5 : HasDerivAt (fun r => Real.exp r • (C1 - ∫ s in T..r, q1Int F s))
      (Real.exp t • (0 - q1Int F t) + (Real.exp t * 1) • (C1 - ∫ s in T..t, q1Int F s)) t :=
    hasDerivAt_exp_smul (hasDerivAt_id' t)
      ((hasDerivAt_const t C1).sub (hasDerivAt_primitive (continuousOn_q1Int hFc) ht'))
  have d6 : HasDerivAt (fun r => Real.exp (2 * r) • (C2 - ∫ s in T..r, q2Int F s))
      (Real.exp (2 * t) • (0 - q2Int F t) + (Real.exp (2 * t) * (2 * 1)) •
        (C2 - ∫ s in T..t, q2Int F s)) t :=
    hasDerivAt_exp_smul ((hasDerivAt_id' t).const_mul 2)
      ((hasDerivAt_const t C2).sub (hasDerivAt_primitive (continuousOn_q2Int hFc) ht'))
  have dG := ((d1.add d2).add (d3.add d4)).sub (d5.add d6)
  have hev : u =ᶠ[𝓝 t] G := by
    filter_upwards [Ioi_mem_nhds ht'] with r hr using hEq r (Ioi_subset_Ici_self hr)
  refine (dG.congr_of_eventuallyEq hev).congr_deriv ?_
  -- identify the derivative with `-A u - e^{-t} H_n u` at `t`
  have hFt : Real.exp (-t) • Hmode n (u t) = -(F t) := by
    simp only [hF_def, halfLineRHS, add_zero, neg_neg]
  have hres := slot_resolution (F t)
  have hq1I : IntegrableOn (q1Int F) (Ioi T) := integrableOn_q1Int_Ioi hFc hFb
  have hq2I : IntegrableOn (q2Int F) (Ioi T) := integrableOn_q2Int_Ioi hFc hFb
  have hA1 := amode_intervalIntegral (continuousOn_p1Int hFc) ht'.le (amode_p1Int F)
  have hA2 := amode_intervalIntegral (continuousOn_p2Int hFc) ht'.le (amode_p2Int F)
  have hA3 := amode_intervalIntegral (continuousOn_q1Int hFc) ht'.le (amode_q1Int F)
  have hA4 := amode_intervalIntegral (continuousOn_q2Int hFc) ht'.le (amode_q2Int F)
  have hA5 : Amode C1 = (-1 : ℝ) • C1 := amode_integral_Ioi hq1I (amode_q1Int F)
  have hA6 : Amode C2 = (-2 : ℝ) • C2 := amode_integral_Ioi hq2I (amode_q2Int F)
  rw [hFt, hEq t ht'.le]
  simp only [hG_def, map_add, map_sub, map_smul, amode_E1, amode_E2, hA1, hA2, hA3, hA4, hA5,
    hA6, exp_smul_p1Int, exp_smul_p2Int, smul_sub, smul_zero, zero_sub, smul_neg,
    exp_smul_q1Int, exp_smul_q2Int]
  have hneg : -(F t) = -(slotMat (cast24 E1coord) (F t) + slotMat (cast24 E2coord) (F t) +
      slotMat (cast24 Em1coord) (F t) + slotMat (cast24 Em2coord) (F t)) := by
    rw [hres]
  rw [hneg]
  module

/-! ## 4. Exact consumer: the accepted 863 logarithmic pullback for the same `U` -/

theorem homogeneous_halfLine_log_pullback
    (n : Fin 3 → ℤ) (T : ℝ) (hT : -Real.log 4 < T)
    (hSmall : 10 * Real.exp (-T) * ‖Hmode n‖ < (1 / 2 : ℝ))
    (U : BoundedContinuousFunction (Ici T) ModeState)
    (a : ModeState) (ha : a ∈ EPlusSpace n)
    (hU : IsHalfLineSolution n T (fun _ => 0) (extendIci T U) a) :
    ∀ y ∈ Ioo 0 (Real.exp (-T)),
      HasDerivAt (fun z => extendIci T U (-Real.log z))
        ((y⁻¹ • Amode + Hmode n) (extendIci T U (-Real.log y))) y :=
  MWLitModeTimeChange863.log_pullback_derivative n T (extendIci T U)
    (homogeneous_halfLine_hasDerivAt n T hT hSmall U a ha hU)

end MWLitHalfLineHomogeneousODE881
