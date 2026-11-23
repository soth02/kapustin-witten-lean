import A3UniformGeometryMeasure

set_option autoImplicit false
noncomputable section
namespace KWA3PhysicalEnergyGeometry
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget
open KWA1PullbackJets KWAlignedAugmentedSource KWA1GeometryInverse KWA1Operator
open KWA3WeakCoordinateMeasure KWA3UniformGeometryMeasure
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

/-- A single radius controls actual inverse first jets everywhere. The
derivative is multiplied by height; its raw norm is not asserted bounded. -/
theorem small_inverse_energy_coefficients (d : Data) (hd : ValidData d) :
    ∃D : ℝ,0≤D ∧ ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,
      amplitudeSize s<rho → ValidGeometry d s ∧ ∀p∈halfSpace,
        ‖jacobian (Function.invFun (alignment d s)) p‖≤2 ∧
        ‖p 3 • jacobianJet (Function.invFun (alignment d s)) p‖≤1 ∧
        |(fderiv ℝ (alignment d s) p).det|≤D := by
  obtain ⟨D,hD,r,hr,hg⟩ := uniform_geometry_measure d hd
  obtain ⟨C,hC,t,ht,hm⟩ := uniform_matrix_bounds d hd
  refine ⟨D,hD,min r (min t (1/(C+1))),lt_min hr (lt_min ht (by positivity)),?_⟩
  intro s hs
  have hsr := hs.trans_le (min_le_left _ _)
  have hrest := hs.trans_le (min_le_right _ _)
  have hst := hrest.trans_le (min_le_left _ _)
  have hsmall := hrest.trans_le (min_le_right _ _)
  obtain ⟨hgeo,hbounds⟩ := hg s hsr
  have ha : 0≤amplitudeSize s := by unfold amplitudeSize; positivity
  have hCa : C*amplitudeSize s≤1 := by
    have h := (lt_div_iff₀ (by linarith : 0<C+1)).mp hsmall
    nlinarith
  refine ⟨hgeo,?_⟩
  intro p hp
  have hq := inverse_maps_halfSpace d s hgeo hp
  have hback := Function.rightInverse_invFun hgeo.2.1.surjective p
  have hheight := inverse_alignment_height d s hgeo.2.1.surjective p
  have hder := (hm s hst (Function.invFun (alignment d s) p) hq).2.2
  rw [hback,hheight] at hder
  refine ⟨inverse_jacobian_norm_of_aligned_bound d s hgeo
    (fun q hq=>(hbounds q hq).2.1) p hp,hder.trans hCa,(hbounds p hp).2.2⟩

end KWA3PhysicalEnergyGeometry
