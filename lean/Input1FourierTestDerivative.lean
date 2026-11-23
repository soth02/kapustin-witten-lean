import Input1LocalizedFourierMoments
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open MeasureTheory Filter Set
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Input1RegularityFourier

noncomputable def angle (ξ : SpatialPoint) : SpatialPoint→L[ℝ]ℝ := ∑ j : Fin 3, ξ j • (ContinuousLinearMap.proj j)
theorem angle_apply (ξ z : SpatialPoint) : angle ξ z=∑ j, ξ j*z j := by
  simp [angle,ContinuousLinearMap.sum_apply]
theorem angle_single (ξ : SpatialPoint) (j : Fin 3) : angle ξ (Pi.single j 1)=ξ j := by
  rw [angle_apply];simp [Pi.single_apply,eq_comm]

theorem oscillating_derivative {χ : SpatialPoint→ℝ} (hc : Test χ) (ξ : SpatialPoint) (θ : ℝ) (j : Fin 3) (z : SpatialPoint) :
    spatialCoordDeriv (fun w => χ w*wave ξ (θ-Real.pi/2) w) z j =
      dc χ j z*wave ξ (θ-Real.pi/2) z+ξ j*(χ z*wave ξ θ z) := by
  let a := angle ξ
  let v := θ-Real.pi/2
  have h := ((Real.hasDerivAt_cos (a z+v)).comp_hasFDerivAt z (a.hasFDerivAt.add_const v))
  have eq : wave ξ v=fun w => Real.cos (a w+v) := by ext w;rw [wave,angle_apply]
  have h' := ((hc.1.differentiable (by simp) z).hasFDerivAt.mul h).fderiv
  rw [dc_eq (hc.1.mul (wave_smooth ξ _)) j z]
  change fderiv ℝ (fun w=>χ w*wave ξ v w) z (Pi.single j 1)=_
  rw [eq]
  simp only [Function.comp_apply] at h'
  rw [h']
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    angle_single,dc,a,v,wave,angle_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.id_apply]
  rw [show (∑ j : Fin 3, ξ j*z j)+(θ-Real.pi/2)=(∑ j : Fin 3, ξ j*z j)+θ-Real.pi/2 by ring,Real.sin_sub_pi_div_two]
  simp only [←angle_apply,angle_single]
  ring

def TestWeak {m : ℕ} (A : Fin 3→E m→L[ℝ]E m)
    (V : SpatialPoint→E m→L[ℝ]E m) (f : SpatialPoint→E m) : Prop :=
    ∀ φ : SpatialPoint→ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆spatialH →
    (∀ j : Fin 3, Integrable (fun z => spatialCoordDeriv φ z j • A j (f z)) spatialMeasure) ∧
    Integrable (fun z => φ z • V z (f z)) spatialMeasure ∧
    (∑ j : Fin 3, ∫ z, spatialCoordDeriv φ z j • A j (f z) ∂spatialMeasure) =
      ∫ z, φ z • V z (f z) ∂spatialMeasure

theorem weak_moment {m : ℕ} {A : Fin 3→E m→L[ℝ]E m} {V : SpatialPoint→E m→L[ℝ]E m}
    {f : SpatialPoint→E m} (hf : Local f) (hw : TestWeak A V f) {χ : SpatialPoint→ℝ} (hc : Test χ)
    (ξ : SpatialPoint) (θ : ℝ) :
    (∑ j : Fin 3, ξ j • A j (moment f χ ξ θ)) =
      (∫ z, (χ z*wave ξ (θ-Real.pi/2) z) • V z (f z) ∂spatialMeasure) -
        ∑ j : Fin 3, A j (moment f (dc χ j) ξ (θ-Real.pi/2)) := by
  let v := θ-Real.pi/2
  let w := fun z => χ z*wave ξ v z
  have ht : Test w := hc.mul_local (wave_smooth ξ v).contDiffOn
  have eq := (hw w ht.1 ht.2.1 ht.2.2).2.2
  have hj (j : Fin 3) : (∫ z, spatialCoordDeriv w z j • A j (f z) ∂spatialMeasure) =
      A j (moment f (dc χ j) ξ v)+ξ j • A j (moment f χ ξ θ) := by
    let G := fun z => (dc χ j z*wave ξ v z) • f z
    let H := fun z => (χ z*wave ξ θ z) • f z
    have hG : Integrable G spatialMeasure := moment_integrable hf (hc.derivative j) ξ v
    have hH : Integrable H spatialMeasure := moment_integrable hf hc ξ θ
    have E' (z : SpatialPoint) : spatialCoordDeriv w z j • A j (f z) =
        A j (G z)+ξ j • A j (H z) := by
      dsimp only [w,G,H]
      rw [oscillating_derivative hc ξ θ j z,add_smul,map_smul,map_smul]
      simp only [smul_smul,v]
    simp only [E']
    have hiG : Integrable (fun z => A j (G z)) spatialMeasure := (A j).integrable_comp hG
    have hiH : Integrable (fun z => A j (H z)) spatialMeasure := (A j).integrable_comp hH
    have hi : Integrable (fun z => ξ j • A j (H z)) spatialMeasure := hiH.smul (ξ j)
    rw [integral_add hiG hi,integral_smul,(A j).integral_comp_comm hG,(A j).integral_comp_comm hH]
    rfl
  rw [←eq];simp only [hj,Finset.sum_add_distrib];abel

end Input1RegularityFourier
