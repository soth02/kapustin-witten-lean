import A3LocalizedNormalizedEnergyMultiplier

/-! Boundedness of the actual cutoff-and-inverse-rotation first jet uses
compactness, including height zero, and its literal support. -/
set_option autoImplicit false
noncomputable section
namespace KWA3LocalizedNormalizedEnergyBound
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA4FrameExtraction
open KWTargetBoundary KWMinimumTarget KWTargetApproximation
open KWA3LocalizedNormalizedEnergyJet KWA3LocalizedNormalizedEnergyMultiplier
open KWA3RotationPhysical KWA3GaugeActualFirstJets KWA3StaticCommutator KWA3RotationAction
open KWA3NormIntegrals KWA3WeightedDomainEntry MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

theorem localized_jet_bound (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (hQ : ContDiff ℝ (∞ : WithTop ℕ∞) (frameMatrix3 d s))
    (K : Set BoundaryPoint) (hK : IsCompact K) (hKU : K ⊆ physicalOrdinary d s)
    (chi : Point → ℝ) (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi)
    (hs : tsupport chi ⊆ {p | boundaryPoint p∈K ∧ p 3≤1}) :
    ∃ C : ℝ, 0≤C ∧ ∀p∈halfSpace,
      ‖boundedJetAction (matrixFirstJet (localizedMatrix d s chi) p)‖≤C := by
  have hM := localizedMatrix_smooth d s hg hQ K hKU chi hc (fun _ hp=>(hs hp).1)
  obtain ⟨C,hC⟩ := (compactCylinder_compact K hK).exists_bound_of_continuousOn
    (boundedJetAction.continuous.comp (matrixFirstJet_continuous _ hM)).continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro p hp
  by_cases hw : p∈compactCylinder K
  · exact (hC p hw).trans (le_max_left _ _)
  · have hn : p∉tsupport chi := by
      intro h
      exact hw ⟨(hs h).1,le_of_lt hp,(hs h).2⟩
    have hz : localizedMatrix d s chi =ᶠ[𝓝 p] 0 := by
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hn] with q hq
      simp [localizedMatrix,hq]
    have hvalue : localizedMatrix d s chi p=0 := hz.eq_of_nhds
    have hderiv : fderiv ℝ (localizedMatrix d s chi) p=0 := by
      rw [hz.fderiv_eq]
      exact fderiv_const_apply 0
    have hj : matrixFirstJet (localizedMatrix d s chi) p=0 := by
      ext <;> simp [matrixFirstJet,hvalue,hderiv]
    simp only [hj,map_zero,norm_zero]
    exact le_max_right _ _

theorem density_matrix_bound (M : Point → Rot) (v : Correction) (p : Point)
    (hp : p∈halfSpace) (hM : DifferentiableAt ℝ M p)
    (hv : DifferentiableAt ℝ (correctionValue v) p) (C : ℝ)
    (hC : ‖boundedJetAction (matrixFirstJet M p)‖≤C) :
    density (matrixCorrection M v) p≤C^2*density v p := by
  have hb := (boundedJetAction (matrixFirstJet M p)).le_opNorm (energyJet 0 v p)
  rw [←energyJet_matrix_product M v p hp hM hv] at hb
  have hc := norm_nonneg (boundedJetAction (matrixFirstJet M p)) |>.trans hC
  have hh := hb.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
  simpa only [mul_pow,energyJet_norm_sq,weightedCorrection_zero] using hs

theorem matrixCorrection_smooth (M : Point → Rot) (hM : ContDiff ℝ (∞ : WithTop ℕ∞) M)
    (v : Correction) (hv : SmoothCorrection v) : SmoothCorrection (matrixCorrection M v) := by
  change ContDiffOn ℝ (∞ : WithTop ℕ∞) _ halfSpace
  have hr := ((boundedStateAction.contDiff.comp hM).contDiffOn).clm_apply hv
  exact hr

theorem matrix_energy_finite (M : Point → Rot) (hM : ContDiff ℝ (∞ : WithTop ℕ∞) M)
    (v : Correction) (hv : SmoothCorrection v) (hE : FiniteEnergy v)
    (C : ℝ) (hC : ∀p∈halfSpace,‖boundedJetAction (matrixFirstJet M p)‖≤C) :
    energySquared (matrixCorrection M v)<⊤ := by
  have ho : IsOpen halfSpace := isOpen_lt continuous_const (continuous_apply 3)
  have hd : ∀p∈halfSpace,density (matrixCorrection M v) p≤C^2*density v p := by
    intro p hp
    exact density_matrix_bound M v p hp (hM.differentiable (by simp) p)
      ((hv.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)) C (hC p hp)
  have hi : energySquared (matrixCorrection M v)≤ENNReal.ofReal (C^2)*energySquared v := by
    calc
      _ ≤ ∫⁻p,ENNReal.ofReal (C^2*density v p) ∂halfSpaceMeasure := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem ho.measurableSet] with p hp
        exact ENNReal.ofReal_le_ofReal (hd p hp)
      _ = _ := by
        simp_rw [ENNReal.ofReal_mul (sq_nonneg C)]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  exact hi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (energySquared_finite v hE))

end KWA3LocalizedNormalizedEnergyBound
