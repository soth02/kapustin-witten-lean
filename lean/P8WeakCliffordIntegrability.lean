import P8WeakCliffordTesting
import P4CompactIntegrability

/-! Fixed-L integrability uses the cap theta_L ≤ L^6 and the original
local L4/L2 data. No local L8 result is needed for this finite stage. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakClifford
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3EuclideanInteriorEntry KWA3EnergyCarrier
open KWA3PhysicalWeakField KWA3CoreIBP KWActualWeakForce KWP8Truncation
open MeasureTheory Set
open scoped ENNReal

theorem p8_weighted_square_integrable {V : Type*} [NormedAddCommGroup V]
    (mu : Measure Point) (L : ℝ) (hL : 0<L)
    (eta : Point→ℝ) (U : Point→EuclideanState) (Z : Point→V)
    (heta : AEStronglyMeasurable eta mu) (hU : AEStronglyMeasurable U mu)
    (hZ : MemLp Z 2 mu) (Ceta : ℝ) (hb : ∀ᵐp ∂mu,|eta p|≤Ceta) :
    Integrable (fun p=>eta p^2*theta L (U p)*‖Z p‖^2) mu := by
  have ht := (theta_smooth L hL).continuous.comp_aestronglyMeasurable hU
  apply (hZ.integrable_norm_pow (by norm_num : (2:ℕ)≠0)).bdd_mul'
    ((heta.pow 2).mul ht)
  filter_upwards [hb] with p hp
  change ‖eta p^2*theta L (U p)‖≤Ceta^2*L^6
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (theta_nonneg L _))]
  exact mul_le_mul (KWP4CompactIntegrability.square_bound _ _ hp)
    (theta_le_cap L hL (U p)) (theta_nonneg L _) (sq_nonneg Ceta)

structure P8FiniteData (mu : Measure Point) (L : ℝ) (eta : Point→ℝ)
    (U : Point→EuclideanState) (J : Point→Fin 4→EuclideanState)
    (F : Point→EuclideanRows) : Prop where
  energy_integrable : Integrable (fun p=>eta p^2*theta L (U p)*∑i : Fin 4,‖J p i‖^2) mu
  boundary_integrable : Integrable (fun p=>theta L (U p)*‖U p‖^2*∑i : Fin 4,(D eta i p)^2) mu
  force_integrable : Integrable (fun p=>eta p^2*theta L (U p)*‖F p‖^2) mu
  psi_integrable : Integrable (fun p=>∑i : Fin 4,(p8Psi L eta U J p i)^2) mu

/-- All finite integrals for the actual p=8 test are supplied by the
original physical entry. The local L8 gain is reserved for the later
uniform-in-L estimate, and does not enter here. -/
theorem physical_p8_finite_data (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0≤nu) (X : EnergyCarrier nu)
    (he : EuclideanEntry d s nu hnu X)
    (eta : Point→ℝ) (heta : scalarTest eta) (L : ℝ) (hL : 0<L) :
    P8FiniteData (halfSpaceMeasure.restrict (tsupport eta)) L eta
      (fieldVector (physicalField d s nu X))
      (weakGradient (physicalWeakDerivative d s nu hnu X))
      (actualForce (approximation d s) (physicalField d s nu X)) := by
  let K := tsupport eta
  let mu := halfSpaceMeasure.restrict K
  let U := fieldVector (physicalField d s nu X)
  let J := weakGradient (physicalWeakDerivative d s nu hnu X)
  let F := actualForce (approximation d s) (physicalField d s nu X)
  have hK : IsCompact K := heta.2.1
  have hm : halfSpaceMeasure K<⊤ :=
    lt_of_le_of_lt (Measure.restrict_apply_le halfSpace K) hK.measure_lt_top
  letI : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr hm.ne
  have hu4 : MemLp U 4 mu := he.2.2.1 K hK
  have hu2 : MemLp U 2 mu := hu4.mono_exponent (by norm_num)
  have hj : ∀i,MemLp (fun p=>J p i) 2 mu := entry_gradient_memLp d s nu hnu X he K hK
  have hf : MemLp F 2 mu := entry_force_memLp d s nu hnu X he K hK heta.2.2
  have hetaM : AEStronglyMeasurable eta mu := heta.1.continuous.aestronglyMeasurable
  obtain ⟨Ceta,hCeta⟩ := hK.exists_bound_of_continuousOn heta.1.continuous.continuousOn
  have hb (p : Point) (hp : p∈K) : |eta p|≤|Ceta| :=
    (hCeta p hp).trans (le_abs_self Ceta)
  have hbeta : ∀ᵐp ∂mu,|eta p|≤|Ceta| := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    exact hb p hp
  have hE := integrable_finset_sum Finset.univ (fun i _=>
    p8_weighted_square_integrable mu L hL eta U (fun p=>J p i)
      hetaM hu4.1 (hj i) |Ceta| hbeta)
  have hE' : Integrable (fun p=>eta p^2*theta L (U p)*∑i : Fin 4,‖J p i‖^2) mu := by
    simpa only [Finset.mul_sum] using hE
  have hC := p8_weighted_square_integrable mu L hL eta U F hetaM hu4.1 hf |Ceta| hbeta
  have hB (i : Fin 4) : Integrable (fun p=>(D eta i p)^2*theta L (U p)*‖U p‖^2) mu := by
    have hcont := (D_smooth eta heta.1 i).continuous
    obtain ⟨Ca,hCa⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    apply p8_weighted_square_integrable mu L hL (D eta i) U U
      hcont.aestronglyMeasurable hu4.1 hu2 |Ca|
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    exact (hCa p hp).trans (le_abs_self Ca)
  have hB' : Integrable (fun p=>theta L (U p)*‖U p‖^2*∑i : Fin 4,(D eta i p)^2) mu := by
    convert integrable_finset_sum Finset.univ (fun i _=>hB i) using 1
    funext p
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hp := (actual_p8_derivative_memLp d s hg nu hnu X eta heta L hL).2
  have hmul : mu≤volume := (Measure.restrict_le_self).trans Measure.restrict_le_self
  have hPsi : Integrable (fun p=>∑i : Fin 4,(p8Psi L eta U J p i)^2) mu := by
    apply integrable_finset_sum Finset.univ
    intro i _
    simpa only [Real.norm_eq_abs,sq_abs] using
      ((hp i).mono_measure hmul).integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  exact ⟨hE',hB',hC,hPsi⟩

end KWWeakClifford
