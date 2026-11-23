import P4CompactIntegrability
import WeakCliffordP4Testing

noncomputable section
set_option autoImplicit false
namespace KWP4ActualIntegrability
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3EuclideanInteriorEntry KWA3EnergyCarrier
open KWA3PhysicalWeakField KWA3CoreIBP KWWeakClifford KWActualWeakForce
open KWP4Truncation KWP4CompactIntegrability MeasureTheory Filter Set
open scoped ENNReal ContDiff

structure P4FiniteData (mu : Measure Point) (L : ℝ) (η : Point→ℝ)
    (U : Point→E) (J : Point→Fin 4→E) (F : Point→EuclideanRows) : Prop where
  energy_integrable : Integrable (fun p=>η p^2*theta L (U p)*∑i : Fin 4,‖J p i‖^2) mu
  boundary_integrable : Integrable (fun p=>theta L (U p)*‖U p‖^2*∑i : Fin 4,(D η i p)^2) mu
  force_integrable : Integrable (fun p=>η p^2*theta L (U p)*‖F p‖^2) mu
  psi_integrable : Integrable (fun p=>∑i : Fin 4,p4Psi L η U J p i^2) mu
  four_integrable : Integrable (fun p=>η p^2*‖U p‖^4) mu
  two_integrable : Integrable (fun p=>η p^2*‖U p‖^2) mu
  uniform_boundary_integrable : Integrable (fun p=>‖U p‖^4*∑i : Fin 4,(D η i p)^2) mu
  boundary_le : (∫p,theta L (U p)*‖U p‖^2*∑i : Fin 4,(D η i p)^2 ∂mu)≤
    ∫p,‖U p‖^4*∑i : Fin 4,(D η i p)^2 ∂mu

/-- Every finite integral and the bound uniform in L are supplied by the
original local L4 field, local L2 derivative/force, and actual smooth cutoff. -/
theorem physical_p4_finite_data (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0≤nu) (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X)
    (η : Point→ℝ) (hη : scalarTest η) (L : ℝ) (hL : 0<L) :
    P4FiniteData (halfSpaceMeasure.restrict (tsupport η)) L η
      (fieldVector (physicalField d s nu X))
      (weakGradient (physicalWeakDerivative d s nu hnu X))
      (actualForce (approximation d s) (physicalField d s nu X)) := by
  let K := tsupport η
  let mu := halfSpaceMeasure.restrict K
  let U := fieldVector (physicalField d s nu X)
  let J := weakGradient (physicalWeakDerivative d s nu hnu X)
  let F := actualForce (approximation d s) (physicalField d s nu X)
  have hK : IsCompact K := hη.2.1
  have hm : halfSpaceMeasure K<⊤ :=
    lt_of_le_of_lt (Measure.restrict_apply_le halfSpace K) hK.measure_lt_top
  letI : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr hm.ne
  have hu4 : MemLp U 4 mu := he.2.2.1 K hK
  have hu2 : MemLp U 2 mu := hu4.mono_exponent (by norm_num)
  have hj : ∀i,MemLp (fun p=>J p i) 2 mu := entry_gradient_memLp d s nu hnu X he K hK
  have hf : MemLp F 2 mu := entry_force_memLp d s nu hnu X he K hK hη.2.2
  have hηm : AEStronglyMeasurable η mu := hη.1.continuous.aestronglyMeasurable
  have ham (i : Fin 4) : AEStronglyMeasurable (D η i) mu :=
    (D_smooth η hη.1 i).continuous.aestronglyMeasurable
  obtain ⟨Cη,hCη⟩ := hK.exists_bound_of_continuousOn hη.1.continuous.continuousOn
  have hac : Continuous (fun p=>fun i : Fin 4=>D η i p) :=
    continuous_pi (fun i=>(D_smooth η hη.1 i).continuous)
  obtain ⟨Ca,hCa⟩ := hK.exists_bound_of_continuousOn hac.continuousOn
  have hbη : ∀ᵐp ∂mu,|η p|≤|Cη| := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    exact (hCη p hp).trans (le_abs_self Cη)
  have hba (i : Fin 4) : ∀ᵐp ∂mu,|D η i p|≤|Ca| := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    exact ((norm_le_pi_norm (fun i=>D η i p) i).trans (hCa p hp)).trans (le_abs_self Ca)
  have hE := KWP4CompactIntegrability.energy_integrable mu L hL η U J hηm hu4.1 hj |Cη| hbη
  have hB := KWP4CompactIntegrability.boundary_integrable mu L hL (fun p i=>D η i p) U ham hu2 |Ca| hba
  have hF := forcing_integrable mu L hL η U F hηm hu4.1 hf |Cη| hbη
  have hPsi := psi_sum_integrable mu L hL η (fun p i=>D η i p) U J
    hηm ham hu2 hj |Cη| |Ca| hbη hba
  have hMom := cutoff_moments mu η U hηm hu4 |Cη| hbη
  have hUniform := boundary_uniform_integral mu L hL (fun p i=>D η i p) U ham hu4 |Ca| hba
  exact ⟨hE,hB,hF,hPsi,hMom.1,hMom.2,hUniform.1,hUniform.2⟩

end KWP4ActualIntegrability
