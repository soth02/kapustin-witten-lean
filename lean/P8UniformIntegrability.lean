import P8TruncationDefs
import P4ActualIntegrability

noncomputable section
set_option autoImplicit false
namespace KWP8UniformIntegrability
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3EuclideanInteriorEntry KWA3EnergyCarrier
open KWA3PhysicalWeakField KWA3CoreIBP KWWeakClifford KWP8Truncation
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

structure UniformData (mu : Measure Point) (η : Point→ℝ) (U : Point→E) : Prop where
  eight_integrable : Integrable (fun p=>η p^2*‖U p‖^8) mu
  six_integrable : Integrable (fun p=>η p^2*‖U p‖^6) mu
  boundary_integrable : Integrable (fun p=>‖U p‖^8*∑i : Fin 4,(D η i p)^2) mu
  boundary_le : ∀L : ℝ,0<L→
    (∫p,theta L (U p)*‖U p‖^2*∑i : Fin 4,(D η i p)^2 ∂mu)≤
      ∫p,‖U p‖^8*∑i : Fin 4,(D η i p)^2 ∂mu

/-- All uniform remainders depend on L8 on one fixed compact support. The
same support is retained for every truncation parameter. -/
theorem physical_uniform_data
    (d : Data) (s : Amplitude) (nu : ℝ) (X : EnergyCarrier nu)
    (η : Point→ℝ) (hη : scalarTest η)
    (hu8 : MemLp (fieldVector (physicalField d s nu X)) 8
      (halfSpaceMeasure.restrict (tsupport η))) :
    UniformData (halfSpaceMeasure.restrict (tsupport η)) η
      (fieldVector (physicalField d s nu X)) := by
  let K := tsupport η
  let mu := halfSpaceMeasure.restrict K
  let U := fieldVector (physicalField d s nu X)
  have hK : IsCompact K := hη.2.1
  have hm : halfSpaceMeasure K<⊤ :=
    lt_of_le_of_lt (Measure.restrict_apply_le halfSpace K) hK.measure_lt_top
  letI : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr hm.ne
  have hu : MemLp U 8 mu := hu8
  have hu6 : MemLp U 6 mu := hu.mono_exponent (by norm_num)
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
  have h8 := hu.integrable_norm_pow (by norm_num : (8:ℕ)≠0)
  have h6 := hu6.integrable_norm_pow (by norm_num : (6:ℕ)≠0)
  have he := KWP4CompactIntegrability.cutoff_moment_integrable mu η U 8 hηm h8 |Cη| hbη
  have hs := KWP4CompactIntegrability.cutoff_moment_integrable mu η U 6 hηm h6 |Cη| hbη
  have hi := integrable_finset_sum Finset.univ (fun i _ =>
    KWP4CompactIntegrability.cutoff_moment_integrable mu (D η i) U 8 (ham i) h8 |Ca| (hba i))
  have hi0 : Integrable (fun p=>‖U p‖^8*∑i : Fin 4,(D η i p)^2) mu := by
    convert hi using 1
    funext p
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨he,hs,hi0,?_⟩
  intro L hL
  have hle (p : Point) : theta L (U p)*‖U p‖^2*∑i : Fin 4,(D η i p)^2 ≤
      ‖U p‖^8*∑i : Fin 4,(D η i p)^2 := by
    have hsum : 0≤∑i : Fin 4,(D η i p)^2 := Finset.sum_nonneg fun i _=>sq_nonneg _
    have ht := mul_le_mul_of_nonneg_right (theta_le_norm_six L hL (U p))
      (mul_nonneg (sq_nonneg ‖U p‖) hsum)
    convert ht using 1 <;> ring
  have hmeas : AEStronglyMeasurable
      (fun p=>theta L (U p)*‖U p‖^2*∑i : Fin 4,(D η i p)^2) mu :=
    (((theta_smooth L hL).continuous.comp_aestronglyMeasurable hu.1).mul
      (hu.1.norm.pow 2)).mul (Finset.aestronglyMeasurable_sum _ (fun i _=>(ham i).pow 2))
  have hbi := hi0.mono' hmeas (Eventually.of_forall fun p=>by
    rw [Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (theta_nonneg L (U p)) (sq_nonneg ‖U p‖))
      (Finset.sum_nonneg fun i _=>sq_nonneg (D η i p)))]
    exact hle p)
  exact integral_mono_ae hbi hi0 (Eventually.of_forall hle)

end KWP8UniformIntegrability
