import KerRealBoundedMollifierConvolution1062
import Mathlib.MeasureTheory.Integral.Prod
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealMollifierTestFubini1065

/-- For `0 < a`, the scaled spatial profile `rho` is globally integrable on `SpatialPoint`,
derived directly from continuity and compact support in `KerRealScaledProfileSmooth1057`. -/
theorem scaled_profile_integrable (a : ℝ) (ha : 0 < a) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    Integrable rho (volume : Measure SpatialPoint) := by
  intro rho
  exact (KerRealScaledProfileSmooth1057.scaled_profile_contDiff a).continuous.integrable_of_hasCompactSupport
    (KerRealScaledProfileSmooth1057.hasCompactSupport_scaled_profile a ha)

/-- Global norm bound for a compactly supported `C^∞` test function `phi` on `SpatialPoint`. -/
theorem exists_bound_of_contDiff_hasCompactSupport
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hcompact : HasCompactSupport phi) :
    ∃ C : ℝ, ∀ x : SpatialPoint, ‖phi x‖ ≤ C :=
  hcompact.exists_bound_of_continuous hphi.continuous

/-- Joint product integrability of the unmultiplied convolution integrand
`p ↦ rho p.2 * G (p.1 - p.2)` on `volume.prod volume` via `Integrable.convolution_integrand`
with `ContinuousLinearMap.lsmul ℝ ℝ`. -/
theorem convolution_product_integrable
    (a : ℝ) (ha : 0 < a) (G : SpatialPoint → ℝ)
    (hG : Integrable G (volume : Measure SpatialPoint)) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    Integrable (fun p : SpatialPoint × SpatialPoint => rho p.2 * G (p.1 - p.2))
      ((volume : Measure SpatialPoint).prod volume) := by
  intro rho
  have hconv := (scaled_profile_integrable a ha).convolution_integrand
    (ContinuousLinearMap.lsmul ℝ ℝ) hG
  simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hconv

/-- Product integrability of `Phi(x, z) = rho z * G (x - z) * phi x` on `volume.prod volume`. -/
theorem phi_product_integrable
    (a : ℝ) (ha : 0 < a) (G : SpatialPoint → ℝ)
    (hG : Integrable G (volume : Measure SpatialPoint))
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hcompact : HasCompactSupport phi) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    Integrable (fun p : SpatialPoint × SpatialPoint => rho p.2 * G (p.1 - p.2) * phi p.1)
      ((volume : Measure SpatialPoint).prod volume) := by
  intro rho
  obtain ⟨C, hC⟩ := exists_bound_of_contDiff_hasCompactSupport phi hphi hcompact
  have hmeas : AEStronglyMeasurable (fun p : SpatialPoint × SpatialPoint => phi p.1)
      ((volume : Measure SpatialPoint).prod volume) :=
    (hphi.continuous.comp continuous_fst).aestronglyMeasurable
  have hbdd := (convolution_product_integrable a ha G hG).bdd_mul hmeas ⟨C, fun p => hC p.1⟩
  simpa only [mul_comm (phi _)] using hbdd

/-- Tensor-product integrability of `p ↦ |G p.1| * |rho p.2|` on `volume.prod volume`. -/
theorem tensor_abs_product_integrable
    (a : ℝ) (ha : 0 < a) (G : SpatialPoint → ℝ)
    (hG : Integrable G (volume : Measure SpatialPoint)) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    Integrable (fun p : SpatialPoint × SpatialPoint => |G p.1| * |rho p.2|)
      ((volume : Measure SpatialPoint).prod volume) := by
  intro rho
  exact hG.abs.mul_prod (scaled_profile_integrable a ha).abs

/-- Product integrability of `Psi(y, z) = rho z * G y * phi (y + z)` on `volume.prod volume`,
proved from the tensor product of integrable absolute values, boundedness of `phi (y + z)`,
and explicit product a.e. strong measurability. -/
theorem psi_product_integrable
    (a : ℝ) (ha : 0 < a) (G : SpatialPoint → ℝ)
    (hG : Integrable G (volume : Measure SpatialPoint))
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hcompact : HasCompactSupport phi) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    Integrable (fun p : SpatialPoint × SpatialPoint => rho p.2 * G p.1 * phi (p.1 + p.2))
      ((volume : Measure SpatialPoint).prod volume) := by
  intro rho
  obtain ⟨C, hC⟩ := exists_bound_of_contDiff_hasCompactSupport phi hphi hcompact
  have hdom : Integrable (fun p : SpatialPoint × SpatialPoint => (|G p.1| * |rho p.2|) * C)
      ((volume : Measure SpatialPoint).prod volume) :=
    (tensor_abs_product_integrable a ha G hG).mul_const C
  have hmeas : AEStronglyMeasurable
      (fun p : SpatialPoint × SpatialPoint => rho p.2 * G p.1 * phi (p.1 + p.2))
      ((volume : Measure SpatialPoint).prod volume) :=
    (((scaled_profile_integrable a ha).aestronglyMeasurable.snd).mul hG.aestronglyMeasurable.fst).mul
      (hphi.continuous.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
  refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm |rho p.2| |G p.1|, ← Real.norm_eq_abs (phi (p.1 + p.2))]
  exact mul_le_mul_of_nonneg_left (hC (p.1 + p.2)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Pointwise identification of the literal mollified integral `u x = ∫ z, rho z * G (x - z)`
with `MeasureTheory.convolution` under `ContinuousLinearMap.lsmul ℝ ℝ` via
`MeasureTheory.convolution_lsmul` and `smul_eq_mul`. -/
theorem u_eq_convolution_apply
    (a : ℝ) (G : SpatialPoint → ℝ) (x : SpatialPoint) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * G (x - z)
    u x = MeasureTheory.convolution rho G (ContinuousLinearMap.lsmul ℝ ℝ)
      (volume : Measure SpatialPoint) x := by
  intro rho u
  simpa only [u, smul_eq_mul] using
    (MeasureTheory.convolution_lsmul (μ := (volume : Measure SpatialPoint))
      (f := rho) (g := G) (x := x)).symm

/-- For every `x`, `u x * phi x = ∫ z, rho z * G (x - z) * phi x`, identifying `u` through
`MeasureTheory.convolution_lsmul` and `smul_eq_mul` before pulling `phi x` inside the `z`-integral. -/
theorem u_mul_phi_eq_integral
    (a : ℝ) (G phi : SpatialPoint → ℝ) (x : SpatialPoint) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * G (x - z)
    u x * phi x = ∫ z : SpatialPoint, rho z * G (x - z) * phi x := by
  intro rho u
  have hu : u x = MeasureTheory.convolution rho G (ContinuousLinearMap.lsmul ℝ ℝ)
      (volume : Measure SpatialPoint) x := u_eq_convolution_apply a G x
  calc
    u x * phi x
        = MeasureTheory.convolution rho G (ContinuousLinearMap.lsmul ℝ ℝ)
            (volume : Measure SpatialPoint) x * phi x := by
          rw [hu]
    _ = (∫ z : SpatialPoint, rho z * G (x - z)) * phi x := by
          simp only [MeasureTheory.convolution_lsmul, smul_eq_mul]
    _ = ∫ z : SpatialPoint, rho z * G (x - z) * phi x :=
          (integral_mul_const (phi x) (fun z : SpatialPoint => rho z * G (x - z))).symm

/-- For every `y`, `G y * Tphi y = ∫ z, rho z * G y * phi (y + z)`. -/
theorem G_mul_Tphi_eq_integral
    (a : ℝ) (G phi : SpatialPoint → ℝ) (y : SpatialPoint) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let Tphi : SpatialPoint → ℝ := fun y => ∫ z : SpatialPoint, rho z * phi (y + z)
    G y * Tphi y = ∫ z : SpatialPoint, rho z * G y * phi (y + z) := by
  intro rho Tphi
  calc
    G y * Tphi y
        = ∫ z : SpatialPoint, G y * (rho z * phi (y + z)) :=
          (integral_const_mul (G y) (fun z : SpatialPoint => rho z * phi (y + z))).symm
    _ = ∫ z : SpatialPoint, rho z * G y * phi (y + z) := by
          congr 1; funext z; ring

/-- Marginal integrability of `x ↦ u x * phi x`, extracted from `phi_product_integrable` via
`Integrable.integral_prod_left`. -/
theorem u_mul_phi_integrable
    (a : ℝ) (ha : 0 < a) (G : SpatialPoint → ℝ)
    (hG : Integrable G (volume : Measure SpatialPoint))
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hcompact : HasCompactSupport phi) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * G (x - z)
    Integrable (fun x : SpatialPoint => u x * phi x) (volume : Measure SpatialPoint) := by
  intro rho u
  have hprod := (phi_product_integrable a ha G hG phi hphi hcompact).integral_prod_left
  have heq : (fun x : SpatialPoint => ∫ z : SpatialPoint, rho z * G (x - z) * phi x) =
      fun x : SpatialPoint => u x * phi x := by
    funext x
    exact (u_mul_phi_eq_integral a G phi x).symm
  rwa [heq] at hprod

/-- Marginal integrability of `y ↦ G y * Tphi y`, extracted from `psi_product_integrable` via
`Integrable.integral_prod_left`. -/
theorem G_mul_Tphi_integrable
    (a : ℝ) (ha : 0 < a) (G : SpatialPoint → ℝ)
    (hG : Integrable G (volume : Measure SpatialPoint))
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hcompact : HasCompactSupport phi) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let Tphi : SpatialPoint → ℝ := fun y => ∫ z : SpatialPoint, rho z * phi (y + z)
    Integrable (fun y : SpatialPoint => G y * Tphi y) (volume : Measure SpatialPoint) := by
  intro rho Tphi
  have hprod := (psi_product_integrable a ha G hG phi hphi hcompact).integral_prod_left
  have heq : (fun y : SpatialPoint => ∫ z : SpatialPoint, rho z * G y * phi (y + z)) =
      fun y : SpatialPoint => G y * Tphi y := by
    funext y
    exact (G_mul_Tphi_eq_integral a G phi y).symm
  rwa [heq] at hprod

/-- For each fixed shift `z`, translating `x = y + z` transforms the inner `x`-integral
`∫ x, rho z * G (x - z) * phi x` into `∫ y, rho z * G y * phi (y + z)` without using evenness of `rho`. -/
theorem integral_fibre_z_translate
    (a : ℝ) (G phi : SpatialPoint → ℝ) (z : SpatialPoint) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    (∫ x : SpatialPoint, rho z * G (x - z) * phi x) =
      ∫ y : SpatialPoint, rho z * G y * phi (y + z) := by
  intro rho
  have hsub :
      (fun x : SpatialPoint => rho z * G (x - z) * phi x) =
        fun x : SpatialPoint => rho z * G (x - z) * phi (x - z + z) := by
    funext x
    rw [sub_add_cancel]
  rw [hsub]
  exact integral_sub_right_eq_self
    (μ := (volume : Measure SpatialPoint))
    (fun y : SpatialPoint => rho z * G y * phi (y + z)) z

/-- Adjoint pairing equality `(∫ x, u x * phi x) = ∫ y, G y * Tphi y`, proved by applying Fubini
to `Phi` (`phi_product_integrable`), translating `x = y + z` for each fixed `z`, and applying
symmetric Fubini to `Psi` (`psi_product_integrable`). -/
theorem mollifier_test_pairing_integral_eq
    (a : ℝ) (ha : 0 < a) (G : SpatialPoint → ℝ)
    (hG : Integrable G (volume : Measure SpatialPoint))
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hcompact : HasCompactSupport phi) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * G (x - z)
    let Tphi : SpatialPoint → ℝ := fun y => ∫ z : SpatialPoint, rho z * phi (y + z)
    (∫ x : SpatialPoint, u x * phi x) = ∫ y : SpatialPoint, G y * Tphi y := by
  intro rho u Tphi
  have hPhi := phi_product_integrable a ha G hG phi hphi hcompact
  have hPsi := psi_product_integrable a ha G hG phi hphi hcompact
  calc
    (∫ x : SpatialPoint, u x * phi x)
        = ∫ x : SpatialPoint, ∫ z : SpatialPoint, rho z * G (x - z) * phi x := by
          congr 1; funext x; exact u_mul_phi_eq_integral a G phi x
    _ = ∫ z : SpatialPoint, ∫ x : SpatialPoint, rho z * G (x - z) * phi x :=
          integral_integral_swap hPhi
    _ = ∫ z : SpatialPoint, ∫ y : SpatialPoint, rho z * G y * phi (y + z) := by
          congr 1; funext z; exact integral_fibre_z_translate a G phi z
    _ = ∫ y : SpatialPoint, ∫ z : SpatialPoint, rho z * G y * phi (y + z) :=
          (integral_integral_swap hPsi).symm
    _ = ∫ y : SpatialPoint, G y * Tphi y := by
          congr 1; funext y; exact (G_mul_Tphi_eq_integral a G phi y).symm

theorem mollifier_test_pairing_fubini
    (a : ℝ) (ha : 0 < a) (G : SpatialPoint → ℝ)
    (hG : Integrable G (volume : Measure SpatialPoint))
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hcompact : HasCompactSupport phi) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * G (x - z)
    let Tphi : SpatialPoint → ℝ := fun y => ∫ z : SpatialPoint, rho z * phi (y + z)
    Integrable (fun p : SpatialPoint × SpatialPoint => rho p.2 * G (p.1 - p.2) * phi p.1)
      ((volume : Measure SpatialPoint).prod volume) ∧
    Integrable (fun p : SpatialPoint × SpatialPoint => rho p.2 * G p.1 * phi (p.1 + p.2))
      ((volume : Measure SpatialPoint).prod volume) ∧
    Integrable (fun x : SpatialPoint => u x * phi x) (volume : Measure SpatialPoint) ∧
    Integrable (fun y : SpatialPoint => G y * Tphi y) (volume : Measure SpatialPoint) ∧
    (∫ x : SpatialPoint, u x * phi x) = ∫ y : SpatialPoint, G y * Tphi y := by
  exact ⟨phi_product_integrable a ha G hG phi hphi hcompact,
    psi_product_integrable a ha G hG phi hphi hcompact,
    u_mul_phi_integrable a ha G hG phi hphi hcompact,
    G_mul_Tphi_integrable a ha G hG phi hphi hcompact,
    mollifier_test_pairing_integral_eq a ha G hG phi hphi hcompact⟩
end KerRealMollifierTestFubini1065
