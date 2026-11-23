import Input2ComplexSpatialCore
open KWSzaHtail258 KWSeamm280 KWHx608 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWTargetApproximation KWMinimumTarget KWE3HExt146 KWA3OutputL2 KWEnergyStepC3S10Lean298 MeasureTheory Set
open scoped ContDiff ENNReal
set_option autoImplicit false
noncomputable section
namespace Input2AngularGraph

private theorem norm_sq_toLp {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X→E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [Input2CanonicalAmbientRadial229.l2_norm_sq_eq_integral]
  exact integral_congr_ae (hf.coeFn_toLp.mono (fun x h=>by simp only [h]))

private theorem dominated_weight {w : X3→CValue} (hw : Test603 w) :
    MemLp (fun x=>(x 2)⁻¹ • w x) 2 muX ∧
    (∫ x, ‖(x 2)⁻¹ • w x‖^2 ∂muX) ≤
      ∫ x, KWA3SliceEnergy.spatialDensity (slots Complex.reCLM w) x+
          KWA3SliceEnergy.spatialDensity (slots Complex.imCLM w) x ∂spatialMeasure := by
  have ha : AEStronglyMeasurable (fun x:X3=>(x 2)⁻¹ • w x) muX :=
    (show Measurable (fun x:X3=>x 2) from measurable_pi_apply (2:Fin 3)).inv.aestronglyMeasurable.smul hw.1.continuous.aestronglyMeasurable
  have hi := (KWPhysConeEnergy.spatialDensity_integrable (slots_core Complex.reCLM hw)).add
    (KWPhysConeEnergy.spatialDensity_integrable (slots_core Complex.imCLM hw))
  have hle (x:X3) : ‖(x 2)⁻¹ • w x‖^2≤KWA3SliceEnergy.spatialDensity (slots Complex.reCLM w) x+
      KWA3SliceEnergy.spatialDensity (slots Complex.imCLM w) x := by
    rw [weighted_norm_sq]
    exact add_le_add (yDensity_le _ _) (yDensity_le _ _)
  refine ⟨(memLp_two_iff_integrable_sq_norm ha).mpr ?_,integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x=>sq_nonneg _) hi (Filter.Eventually.of_forall hle)⟩
  apply hi.mono' (ha.norm.pow 2)
  exact Filter.Eventually.of_forall fun x=>by
    change ‖‖(x 2)⁻¹ • w x‖^2‖≤_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle x

/-- The same guarded physical static estimate for the actual complex L² test operator,
with height measured in the original half-space. -/
theorem spatial_hardy (d : Data) (hd : ValidData d) (hs : ScalarData d) :
    ∃ C : ℝ, 0≤C ∧ ∀ (w : X3→CValue), Test603 w →
      MemLp (fun x=>(x 2)⁻¹ • w x) 2 muX ∧
      (∫ x, ‖(x 2)⁻¹ • w x‖^2 ∂muX)≤C^2*(∫ x, ‖action603 d w x‖^2 ∂muX) := by
  obtain ⟨C,hC,H⟩ := spatial_energy d hd hs
  refine ⟨C,hC,fun w hw=>?_⟩
  obtain ⟨hm,hle⟩ := dominated_weight hw
  have hR := slots_core Complex.reCLM hw
  have hI := slots_core Complex.imCLM hw
  obtain ⟨mr,hr⟩ := H _ hR
  obtain ⟨mi,hi⟩ := H _ hI
  rw [integral_add (KWPhysConeEnergy.spatialDensity_integrable hR)
    (KWPhysConeEnergy.spatialDensity_integrable hI)] at hle
  refine ⟨hm,(hle.trans (add_le_add hr hi)).trans_eq ?_⟩
  rw [←mul_add,norm_sq_toLp mr,norm_sq_toLp mi,←integral_add
    ((memLp_two_iff_integrable_sq_norm mr.1).mp mr) ((memLp_two_iff_integrable_sq_norm mi.1).mp mi)]
  exact congrArg (C^2*·) (integral_congr_ae (Filter.Eventually.of_forall fun x=>(action_norm_sq d w x).symm))

end Input2AngularGraph
