import MWLitHalfLineHomogeneousODE881

open Set Filter MeasureTheory
open scoped Topology
open MWLitSpModeContract784 MWLitSpModeHalfLineExistence849 MWLitModeSpectralResolution856
open MWLitHalfLineHomogeneousODE881
set_option autoImplicit false
noncomputable section
namespace Input3ModeSurjectivity

theorem forced_halfLine_hasDerivAt
    (n : Fin 3 → ℤ) (T : ℝ) (g : ℝ → ModeState)
    (hg : ContinuousOn g (Ici T)) {B : ℝ} (hb : ∀ s ∈ Ici T, ‖g s‖ ≤ B)
    (U : BoundedContinuousFunction (Ici T) ModeState)
    (a : ModeState)
    (hU : IsHalfLineSolution n T g (extendIci T U) a) :
    ∀ t ∈ Ioi T, HasDerivAt (extendIci T U)
      (-(Amode (extendIci T U t)) - (Real.exp (-t) • Hmode n (extendIci T U t) + g t)) t := by
  intro t ht
  have ht' : T < t := ht
  set u := extendIci T U with hu_def
  set F := halfLineRHS n g u with hF_def
  have hFc : ContinuousOn F (Ici T) := continuousOn_halfLineRHS n T g hg U
  have hFb : ∀ s ∈ Ici T, ‖F s‖ ≤ Real.exp (-T) * (‖Hmode n‖ * ‖U‖) + max B 0 :=
    fun _ hs => norm_halfLineRHS_extendIci_le n T g hb U hs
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
  -- The forcing enters with the same sign as the horizontal coefficient in log time.
  have hFt : Real.exp (-t) • Hmode n (u t) + g t = -(F t) := by
    simp only [hF_def, halfLineRHS, neg_neg]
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

end Input3ModeSurjectivity
