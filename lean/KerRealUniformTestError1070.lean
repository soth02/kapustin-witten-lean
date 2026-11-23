import KerRealMollifierTestFubini1065
import KerRealScaledProfileValues1059
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.UniformSpace.HeineCantor
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealUniformTestError1070

/-- Uniform continuity modulus for a compactly supported `C^∞` test function `phi` on `SpatialPoint`:
for every `eta > 0`, there is `d > 0` (independent of center `y` and scale `a`) such that
`|phi (y + z) - phi y| < eta` whenever `‖z‖ < d`. -/
theorem uniform_modulus_of_contDiff_hasCompactSupport
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hcompact : HasCompactSupport phi) (eta : ℝ) (heta : 0 < eta) :
    ∃ d : ℝ, 0 < d ∧ ∀ (y z : SpatialPoint), ‖z‖ < d → |phi (y + z) - phi y| < eta := by
  have huc : UniformContinuous phi :=
    hcompact.uniformContinuous_of_continuous hphi.continuous
  obtain ⟨d, hd, huc_d⟩ := Metric.uniformContinuous_iff.mp huc eta heta
  refine ⟨d, hd, fun y z hz => ?_⟩
  have hdist : dist (y + z) y < d := by
    rwa [dist_eq_norm, add_sub_cancel_left]
  simpa only [Real.dist_eq] using huc_d hdist

/-- Support-localized uniform test oscillation bound: for `0 < a < d` where `d` satisfies
`∀ y z, ‖z‖ < d → |phi (y + z) - phi y| < eta`, every `z ∈ tsupport rho` has `‖z‖ ≤ a < d`
by `KerRealScaledProfileSmooth1057.tsupport_scaled_profile_subset_closedBall`, hence
`|phi (y + z) - phi y| ≤ eta` uniformly in `y`. -/
theorem tsupport_scaled_profile_abs_sub_le
    (phi : SpatialPoint → ℝ) (eta d : ℝ)
    (hd_mod : ∀ (y z : SpatialPoint), ‖z‖ < d → |phi (y + z) - phi y| < eta)
    (a : ℝ) (ha : 0 < a) (had : a < d) (y z : SpatialPoint)
    (hz : z ∈ tsupport (fun w : SpatialPoint => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ w / a ^ 2))) :
    |phi (y + z) - phi y| ≤ eta := by
  have hball : z ∈ Metric.closedBall (0 : SpatialPoint) a :=
    KerRealScaledProfileSmooth1057.tsupport_scaled_profile_subset_closedBall a ha hz
  have hnorm : ‖z‖ ≤ a := mem_closedBall_zero_iff.mp hball
  exact (hd_mod y z (lt_of_le_of_lt hnorm had)).le

/-- Pointwise error bound `|rho z * (phi (y + z) - phi y)| ≤ eta * rho z` for all `y, z : SpatialPoint`
and `0 < a < d`: off `tsupport rho` both sides vanish, while on `tsupport rho` nonnegativity
`KerRealScaledProfileValues1059.scaled_profile_nonneg` and `tsupport_scaled_profile_abs_sub_le` apply. -/
theorem scaled_profile_mul_sub_abs_le
    (phi : SpatialPoint → ℝ) (eta d : ℝ)
    (hd_mod : ∀ (y z : SpatialPoint), ‖z‖ < d → |phi (y + z) - phi y| < eta)
    (a : ℝ) (ha : 0 < a) (had : a < d) (y z : SpatialPoint) :
    let rho : SpatialPoint → ℝ := fun w : SpatialPoint => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ w / a ^ 2)
    |rho z * (phi (y + z) - phi y)| ≤ eta * rho z := by
  intro rho
  by_cases hz : rho z = 0
  · simp only [hz, zero_mul, mul_zero, abs_zero, le_rfl]
  · have htsupp : z ∈ tsupport rho := subset_tsupport rho hz
    have hphi_le : |phi (y + z) - phi y| ≤ eta :=
      tsupport_scaled_profile_abs_sub_le phi eta d hd_mod a ha had y z htsupp
    have hrho_nn : 0 ≤ rho z :=
      KerRealScaledProfileValues1059.scaled_profile_nonneg a ha z
    calc
      |rho z * (phi (y + z) - phi y)|
          = |rho z| * |phi (y + z) - phi y| := abs_mul _ _
      _ = rho z * |phi (y + z) - phi y| := by rw [abs_of_nonneg hrho_nn]
      _ ≤ rho z * eta := mul_le_mul_of_nonneg_left hphi_le hrho_nn
      _ = eta * rho z := mul_comm _ _

/-- Every-center integrability of the shifted test integrand `z ↦ rho z * phi (y + z)` for `0 < a`,
proved from `KerRealMollifierTestFubini1065.scaled_profile_integrable` and
`KerRealMollifierTestFubini1065.exists_bound_of_contDiff_hasCompactSupport` via `Integrable.bdd_mul`. -/
theorem scaled_profile_mul_shift_integrable
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hcompact : HasCompactSupport phi) (a : ℝ) (ha : 0 < a) (y : SpatialPoint) :
    let rho : SpatialPoint → ℝ := fun z : SpatialPoint => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    Integrable (fun z => rho z * phi (y + z)) volume := by
  intro rho
  obtain ⟨C, hC⟩ :=
    KerRealMollifierTestFubini1065.exists_bound_of_contDiff_hasCompactSupport phi hphi hcompact
  have hmeas : AEStronglyMeasurable (fun z : SpatialPoint => phi (y + z)) volume :=
    (hphi.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have hbdd :=
    (KerRealMollifierTestFubini1065.scaled_profile_integrable a ha).bdd_mul hmeas
      ⟨C, fun z => hC (y + z)⟩
  simpa only [mul_comm (phi _)] using hbdd

/-- Integral difference identity `Tphi y - (∫ z, rho z) * phi y = ∫ z, rho z * (phi (y + z) - phi y)`
for `0 < a`, proved using genuine integrability of both `z ↦ rho z * phi (y + z)` and `z ↦ rho z * phi y`. -/
theorem Tphi_sub_mass_mul_eq_integral
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hcompact : HasCompactSupport phi) (a : ℝ) (ha : 0 < a) (y : SpatialPoint) :
    let rho : SpatialPoint → ℝ := fun z : SpatialPoint => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let Tphi : SpatialPoint → ℝ := fun y => ∫ z, rho z * phi (y + z)
    Tphi y - (∫ z, rho z) * phi y = ∫ z, rho z * (phi (y + z) - phi y) := by
  intro rho Tphi
  have hshift_int : Integrable (fun z : SpatialPoint => rho z * phi (y + z)) volume :=
    scaled_profile_mul_shift_integrable phi hphi hcompact a ha y
  have hconst_int : Integrable (fun z : SpatialPoint => rho z * phi y) volume :=
    (KerRealMollifierTestFubini1065.scaled_profile_integrable a ha).mul_const (phi y)
  calc
    Tphi y - (∫ z, rho z) * phi y
        = (∫ z, rho z * phi (y + z)) - ∫ z, rho z * phi y := by
          rw [← integral_mul_const (phi y) rho]
    _ = ∫ z, (rho z * phi (y + z) - rho z * phi y) :=
          (integral_sub hshift_int hconst_int).symm
    _ = ∫ z, rho z * (phi (y + z) - phi y) := by
          congr 1; funext z; ring

/-- Uniform test error bound `|Tphi y - (∫ z, rho z) * phi y| ≤ eta * (∫ z, rho z)` for `0 < a < d`. -/
theorem abs_Tphi_sub_mass_mul_le
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hcompact : HasCompactSupport phi) (eta d : ℝ)
    (hd_mod : ∀ (y z : SpatialPoint), ‖z‖ < d → |phi (y + z) - phi y| < eta)
    (a : ℝ) (ha : 0 < a) (had : a < d) (y : SpatialPoint) :
    let rho : SpatialPoint → ℝ := fun z : SpatialPoint => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let Tphi : SpatialPoint → ℝ := fun y => ∫ z, rho z * phi (y + z)
    |Tphi y - (∫ z, rho z) * phi y| ≤ eta * (∫ z, rho z) := by
  intro rho Tphi
  have hdiff : Tphi y - (∫ z, rho z) * phi y = ∫ z, rho z * (phi (y + z) - phi y) :=
    Tphi_sub_mass_mul_eq_integral phi hphi hcompact a ha y
  have hdom_int : Integrable (fun z : SpatialPoint => eta * rho z) volume :=
    (KerRealMollifierTestFubini1065.scaled_profile_integrable a ha).const_mul eta
  have hbound : ‖∫ z, rho z * (phi (y + z) - phi y)‖ ≤ ∫ z, eta * rho z := by
    refine norm_integral_le_of_norm_le hdom_int (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact scaled_profile_mul_sub_abs_le phi eta d hd_mod a ha had y z
  rw [hdiff, ← Real.norm_eq_abs, ← integral_const_mul eta rho]
  exact hbound

theorem uniform_test_error
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hcompact : HasCompactSupport phi) :
    ∀ eta : ℝ, 0 < eta → ∃ d : ℝ, 0 < d ∧ ∀ a : ℝ, 0 < a → a < d →
    let rho : SpatialPoint → ℝ := fun z : SpatialPoint => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let Tphi : SpatialPoint → ℝ := fun y => ∫ z, rho z * phi (y + z)
    (∀ y, Integrable (fun z => rho z * phi (y + z)) volume) ∧
    ∀ y, |Tphi y - (∫ z, rho z) * phi y| ≤ eta * (∫ z, rho z) := by
  intro eta heta
  obtain ⟨d, hd, hd_mod⟩ :=
    uniform_modulus_of_contDiff_hasCompactSupport phi hphi hcompact eta heta
  refine ⟨d, hd, fun a ha had => ?_⟩
  exact ⟨fun y => scaled_profile_mul_shift_integrable phi hphi hcompact a ha y,
    fun y => abs_Tphi_sub_mass_mul_le phi hphi hcompact eta d hd_mod a ha had y⟩

end KerRealUniformTestError1070
