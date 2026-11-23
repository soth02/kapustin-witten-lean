import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2
import WeakConstant1430
import PrimitiveWeak1430

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

namespace Input2WeakODE402

namespace WeakLinearODE1445

/-- A coefficient continuous on `Ioo a c`, applied to a function locally integrable on
`Ioo a c`, gives a function locally integrable on `Ioo a c`. -/
theorem locallyIntegrableOn_clm_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a c : ℝ} (M : ℝ → F →L[ℝ] F) (hM : ContinuousOn M (Set.Ioo a c)) (w : ℝ → F)
    (hw : LocallyIntegrableOn w (Set.Ioo a c)) :
    LocallyIntegrableOn (fun b => M b (w b)) (Set.Ioo a c) := by
  rw [locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed]
  intro K hKs hK
  have hwK : IntegrableOn w K := hw.integrableOn_compact_subset hKs hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hM.mono hKs)
  have hg : Continuous (Function.uncurry fun (L : F →L[ℝ] F) (x : F) => L x) :=
    isBoundedBilinearMap_apply.continuous
  have hmeas : AEStronglyMeasurable (fun b => M b (w b)) (volume.restrict K) :=
    hg.comp_aestronglyMeasurable₂ ((hM.mono hKs).aestronglyMeasurable hK.measurableSet)
      hwK.aestronglyMeasurable
  have hbd : Integrable (fun b => C * ‖w b‖) (volume.restrict K) :=
    (Integrable.norm hwK).const_mul C
  refine Integrable.mono' hbd hmeas ?_
  refine ae_restrict_of_forall_mem hK.measurableSet fun b hb => ?_
  calc ‖M b (w b)‖ ≤ ‖M b‖ * ‖w b‖ := (M b).le_opNorm (w b)
    _ ≤ C * ‖w b‖ := mul_le_mul_of_nonneg_right (hC b hb) (norm_nonneg _)

/-- Assembly with the primitive `G` abstracted: if `G` is a continuous primitive of
`b ↦ M b (w b)` based at `b0` with the weak-derivative identity, then `C + G` is a classical
solution agreeing a.e. with `w`. -/
theorem assemble {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a c : ℝ} (hac : a < c) (M : ℝ → F →L[ℝ] F)
    (hM : ContinuousOn M (Set.Ioo a c)) (w : ℝ → F)
    (hw : LocallyIntegrableOn w (Set.Ioo a c))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a c →
      ∫ b, deriv φ b • w b = -∫ b, φ b • M b (w b))
    {b0 : ℝ} (hb0 : b0 ∈ Set.Ioo a c) (G : ℝ → F)
    (hGdef : ∀ b, G b = ∫ s in b0..b, M s (w s))
    (hGc : ContinuousOn G (Set.Ioo a c))
    (hGw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a c →
      ∫ b, deriv φ b • G b = -∫ b, φ b • M b (w b)) :
    ∃ V : ℝ → F, ContinuousOn V (Set.Ioo a c) ∧
      (∀ b ∈ Set.Ioo a c, HasDerivAt V (M b (V b)) b) ∧
      ∀ᵐ b ∂(volume : Measure ℝ), b ∈ Set.Ioo a c → w b = V b := by
  have hGl : LocallyIntegrableOn G (Set.Ioo a c) := hGc.locallyIntegrableOn measurableSet_Ioo
  have hul : LocallyIntegrableOn (fun b => w b - G b) (Set.Ioo a c) := hw.sub hGl
  have hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a c → ∫ b, deriv φ b • (w b - G b) = 0 := by
    intro φ hφ hcs hsupp
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    have hd : Continuous (deriv φ) := hφ1.continuous_deriv le_rfl
    have hsd : Function.support (deriv φ) ⊆ tsupport φ := by
      intro x hx
      by_contra h2x
      exact (Function.mem_support.mp hx)
        ((not_mem_tsupport_iff_eventuallyEq.mp h2x).deriv_eq.trans (deriv_const x 0))
    have hdcs : HasCompactSupport (deriv φ) := hcs.mono' hsd
    have hdsupp : tsupport (deriv φ) ⊆ Set.Ioo a c :=
      (closure_minimal hsd (isClosed_tsupport φ)).trans hsupp
    have i1 : Integrable (fun b => deriv φ b • w b) := integrable_test_smul hw hd hdcs hdsupp
    have i2 : Integrable (fun b => deriv φ b • G b) := integrable_test_smul hGl hd hdcs hdsupp
    have hsplit : (fun b => deriv φ b • (w b - G b)) =
        fun b => deriv φ b • w b - deriv φ b • G b := by
      funext b
      exact smul_sub _ _ _
    rw [hsplit, integral_sub i1 i2, h φ hφ hcs hsupp, hGw φ hφ hcs hsupp, sub_self]
  obtain ⟨C, hC⟩ := ae_const_of_weak_deriv_zero hac (fun b => w b - G b) hul hzero
  have hae : ∀ᵐ b ∂(volume : Measure ℝ), b ∈ Set.Ioo a c → w b = C + G b := by
    filter_upwards [hC] with b hb hbI
    exact sub_eq_iff_eq_add.mp (hb hbI)
  have hVc : ContinuousOn (fun b => C + G b) (Set.Ioo a c) := continuousOn_const.add hGc
  have hgc : ContinuousOn (fun s => M s (C + G s)) (Set.Ioo a c) := hM.clm_apply hVc
  refine ⟨fun b => C + G b, hVc, ?_, hae⟩
  intro b hb
  have hEq : ∀ x ∈ Set.Ioo a c, G x = ∫ s in b0..x, M s (C + G s) := by
    intro x hx
    rw [hGdef x]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with s hs hsI
    have hsI' : s ∈ Set.Ioo a c :=
      (Set.ordConnected_Ioo.uIcc_subset hb0 hx) (Set.uIoc_subset_uIcc hsI)
    rw [hs hsI']
  have hII : IntervalIntegrable (fun s => M s (C + G s)) volume b0 b :=
    (hgc.mono (Set.ordConnected_Ioo.uIcc_subset hb0 hb)).intervalIntegrable
  have hsm : StronglyMeasurableAtFilter (fun s => M s (C + G s)) (nhds b) :=
    hgc.stronglyMeasurableAtFilter isOpen_Ioo b hb
  have hca : ContinuousAt (fun s => M s (C + G s)) b :=
    hgc.continuousAt (Ioo_mem_nhds hb.1 hb.2)
  have hD := intervalIntegral.integral_hasDerivAt_right hII hsm hca
  have hD' : HasDerivAt G (M b (C + G b)) b :=
    hD.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hb.1 hb.2) hEq)
  exact hD'.const_add C

end WeakLinearODE1445

theorem weak_linear_ode_C1 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a c : ℝ} (hac : a < c) (M : ℝ → F →L[ℝ] F)
    (hM : ContinuousOn M (Set.Ioo a c)) (w : ℝ → F)
    (hw : LocallyIntegrableOn w (Set.Ioo a c))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a c →
      ∫ b, deriv φ b • w b = -∫ b, φ b • M b (w b)) :
    ∃ V : ℝ → F, ContinuousOn V (Set.Ioo a c) ∧
      (∀ b ∈ Set.Ioo a c, HasDerivAt V (M b (V b)) b) ∧
      ∀ᵐ b ∂(volume : Measure ℝ), b ∈ Set.Ioo a c → w b = V b := by
  have hb0 : (a + c) / 2 ∈ Set.Ioo a c := ⟨by linarith, by linarith⟩
  have hfl : LocallyIntegrableOn (fun b => M b (w b)) (Set.Ioo a c) :=
    WeakLinearODE1445.locallyIntegrableOn_clm_apply M hM w hw
  obtain ⟨hGc, hGw⟩ := primitive_weak_deriv hb0 (fun b => M b (w b)) hfl
  exact WeakLinearODE1445.assemble hac M hM w hw h hb0
    (fun b => ∫ s in ((a + c) / 2)..b, M s (w s)) (fun _ => rfl) hGc hGw

end Input2WeakODE402
