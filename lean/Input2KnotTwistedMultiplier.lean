import Input2KnotMultiplierFamily
import Input2KnotTensorCoreAction
open KWTargetApproximation KWMinimumTarget KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946
open Input2PolarNullTransport925 MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

noncomputable def physicalMultiplier (d : Data) (k : Fin 2) (R : ℝ) (n : Sphere3) : CValue→L[ℝ]CValue :=
  (rawDifference d k R n).comp ((colour k).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)

theorem multiplier_apply (d : Data) (k : Fin 2) (R : ℝ) (n : Sphere3) (v : CValue) :
    physicalMultiplier d k R n v=remainderOp d k R n (colour k v) := rfl

theorem multiplier_complex (d : Data) (k : Fin 2) (R : ℝ) (n : Sphere3) (c : ℂ) (z : CValue) :
    physicalMultiplier d k R n (c • z)=c • physicalMultiplier d k R n z := by
  change rawDifference d k R n (colour k (c • z))=_
  rw [map_smul,difference_complex];rfl

theorem multiplier_product (d : Data) (hs : ScalarData d) (k : Fin 2) {R : ℝ} (hR : 0<R) (z : Ang) :
    AEStronglyMeasurable (fun n : Sphere3=>physicalMultiplier d k R n (z n)) sigma := by
  have hw := (colour k).continuous.comp_aestronglyMeasurable (Lp.memLp z).1
  exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable ((sphere_measurable d hs k hR).prodMk hw)

theorem multiplier_radius (d : Data) (hs : ScalarData d) (k : Fin 2) (n : Sphere3) (hn : 0<(n:Euc3) 2) (z : CValue) :
    ContinuousOn (fun R=>physicalMultiplier d k R n z) (Ioi 0) :=
  (ContinuousLinearMap.apply ℝ CValue (colour k z)).continuous.comp_continuousOn (radius_continuous d hs k n hn)

theorem physical_multiplier_bound (d : Data) (hd : ValidData d) (hs : ScalarData d) (k : Fin 2)
    {ε : ℝ} (he : 0<ε) : ∃ ρ : ℝ, 0<ρ ∧ ∀ R ∈ Ioo 0 ρ, ∀ n : Sphere3, 0<(n:Euc3) 2 →
      (n:Euc3) 2 * ‖physicalMultiplier d k R n‖≤ε := by
  obtain ⟨ρ,hρ,H⟩ := charged_remainder d hd hs k he
  refine ⟨ρ,hρ,fun R hR n hn=>?_⟩
  have hh : ‖physicalMultiplier d k R n‖≤‖rawDifference d k R n‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    simpa only [(colour k).norm_map] using (rawDifference d k R n).le_opNorm (colour k v)
  exact (mul_le_mul_of_nonneg_left hh hn.le).trans (H R hR n hn).le

end Input2KnotRecovery
