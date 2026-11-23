import KerRealMollifierTestFubini1065
import KerRealScaledProfileValues1059
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.UniformSpace.HeineCantor
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealLocalTruncationPairing1070

/-- Lemma 3.1 of Written1031: from `LocallyIntegrableOn g Omega volume`, `K ⊆ Omega`,
and `IsCompact K`, the compact restriction `IntegrableOn g K volume` yields global
integrability `Integrable (K.indicator g) volume` via `integrable_indicator_iff`. -/
theorem truncated_indicator_integrable
    (Omega : Set SpatialPoint)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (K : Set SpatialPoint) (hK : IsCompact K) (hKOmega : K ⊆ Omega) :
    Integrable (K.indicator g) volume :=
  (integrable_indicator_iff hK.isClosed.measurableSet).mpr
    (hg.integrableOn_compact_subset hKOmega hK)

/-- For `0 < a`, if the scaled spatial profile `rho z` is nonzero, then `z` lies in
`tsupport rho ⊆ Metric.closedBall 0 a`, hence `‖z‖ ≤ a` in the Pi sup norm. -/
theorem norm_le_of_scaled_profile_ne_zero
    (a : ℝ) (ha : 0 < a) (z : SpatialPoint)
    (hrho : (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045
        (KerRealRadialLaplacian1025.radialQ z / a ^ 2) ≠ 0) :
    ‖z‖ ≤ a := by
  have hz_supp : z ∈ Function.support (fun w : SpatialPoint => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045
        (KerRealRadialLaplacian1025.radialQ w / a ^ 2)) := hrho
  have hz_ball : z ∈ Metric.closedBall (0 : SpatialPoint) a :=
    KerRealScaledProfileSmooth1057.tsupport_scaled_profile_subset_closedBall a ha
      (subset_tsupport _ hz_supp)
  exact mem_closedBall_zero_iff.mp hz_ball

/-- First discriminating test (Written1031 Lemma 6.3 support localization):
for `s ∈ tsupport phi`, `0 < a`, `a ≤ a0`, `0 < a0`, and `rho z ≠ 0`, the shifted point
`s - z = s + (-z)` satisfies `‖-z‖ ≤ 2 * a0` and hence lies in the compact collar `K`. -/
theorem sub_mem_collar_of_scaled_profile_ne_zero
    (phi : SpatialPoint → ℝ)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K)
    (a : ℝ) (ha : 0 < a) (haa : a ≤ a0)
    (s : SpatialPoint) (hs : s ∈ tsupport phi)
    (z : SpatialPoint)
    (hrho : (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045
        (KerRealRadialLaplacian1025.radialQ z / a ^ 2) ≠ 0) :
    s - z ∈ K := by
  have hz : ‖z‖ ≤ a := norm_le_of_scaled_profile_ne_zero a ha z hrho
  have hnz : ‖-z‖ ≤ 2 * a0 := by
    rw [norm_neg]
    linarith
  rw [sub_eq_add_neg]
  exact hcollar s hs (-z) hnz

/-- Pointwise agreement of raw and truncated mollifier integrands at every center
`x ∈ tsupport phi` and every shift `z : SpatialPoint`. -/
theorem raw_integrand_eq_truncated_on_tsupport
    (g : SpatialPoint → ℝ) (phi : SpatialPoint → ℝ)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K)
    (a : ℝ) (ha : 0 < a) (haa : a ≤ a0)
    (x : SpatialPoint) (hx : x ∈ tsupport phi) (z : SpatialPoint) :
    let rho : SpatialPoint → ℝ := fun z : SpatialPoint => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let gK : SpatialPoint → ℝ := K.indicator g
    rho z * g (x - z) = rho z * gK (x - z) := by
  intro rho gK
  by_cases hrho : rho z = 0
  · rw [hrho, zero_mul, zero_mul]
  · have hmem : x - z ∈ K :=
      sub_mem_collar_of_scaled_profile_ne_zero phi a0 ha0 K hcollar a ha haa x hx z hrho
    dsimp only [gK]
    rw [Set.indicator_of_mem hmem]

/-- Genuine integrability of the raw mollifier integrand `z ↦ rho z * g (x - z)`
for every center `x ∈ tsupport phi`, transferred from `KerRealBoundedMollifierConvolution1062`
applied to `gK = K.indicator g`. -/
theorem raw_integrand_integrable_on_tsupport
    (Omega : Set SpatialPoint)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (phi : SpatialPoint → ℝ)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint)
    (hK : IsCompact K) (hKOmega : K ⊆ Omega)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K)
    (a : ℝ) (ha : 0 < a) (haa : a ≤ a0)
    (x : SpatialPoint) (hx : x ∈ tsupport phi) :
    let rho : SpatialPoint → ℝ := fun z : SpatialPoint => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    Integrable (fun z => rho z * g (x - z)) volume := by
  intro rho
  have hgK : Integrable (K.indicator g) volume :=
    truncated_indicator_integrable Omega g hg K hK hKOmega
  have hintK : Integrable (fun z => rho z * K.indicator g (x - z)) volume :=
    KerRealBoundedMollifierConvolution1062.scaled_profile_mul_integrable a ha (K.indicator g) hgK x
  have heq : (fun z => rho z * K.indicator g (x - z)) = (fun z => rho z * g (x - z)) := by
    funext z
    exact (raw_integrand_eq_truncated_on_tsupport g phi a0 ha0 K hcollar a ha haa x hx z).symm
  rwa [heq] at hintK

/-- Equality of raw and truncated mollified values `u x = uK x` for every `x ∈ tsupport phi`. -/
theorem raw_convolution_eq_truncated_on_tsupport
    (g : SpatialPoint → ℝ) (phi : SpatialPoint → ℝ)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K)
    (a : ℝ) (ha : 0 < a) (haa : a ≤ a0)
    (x : SpatialPoint) (hx : x ∈ tsupport phi) :
    let rho : SpatialPoint → ℝ := fun z : SpatialPoint => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let gK : SpatialPoint → ℝ := K.indicator g
    let u : SpatialPoint → ℝ := fun x => ∫ z, rho z * g (x - z)
    let uK : SpatialPoint → ℝ := fun x => ∫ z, rho z * gK (x - z)
    u x = uK x := by
  intro rho gK u uK
  dsimp only [u, uK]
  congr 1
  funext z
  exact raw_integrand_eq_truncated_on_tsupport g phi a0 ha0 K hcollar a ha haa x hx z

/-- Everywhere pointwise equality `u x * phi x = uK x * phi x`, using `u x = uK x` on
`tsupport phi` and `phi x = 0` outside `tsupport phi`. -/
theorem raw_u_mul_phi_eq_truncated
    (g : SpatialPoint → ℝ) (phi : SpatialPoint → ℝ)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K)
    (a : ℝ) (ha : 0 < a) (haa : a ≤ a0)
    (x : SpatialPoint) :
    let rho : SpatialPoint → ℝ := fun z : SpatialPoint => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let gK : SpatialPoint → ℝ := K.indicator g
    let u : SpatialPoint → ℝ := fun x => ∫ z, rho z * g (x - z)
    let uK : SpatialPoint → ℝ := fun x => ∫ z, rho z * gK (x - z)
    u x * phi x = uK x * phi x := by
  intro rho gK u uK
  by_cases hphix : phi x = 0
  · rw [hphix, mul_zero, mul_zero]
  · have hx_supp : x ∈ tsupport phi := subset_tsupport phi hphix
    have hu : u x = uK x :=
      raw_convolution_eq_truncated_on_tsupport g phi a0 ha0 K hcollar a ha haa x hx_supp
    rw [hu]

/-- Written1031 Lemma 5.1(2) / Lemma 6.3: if `y ∉ K`, then for every shift `z`,
`rho z * phi (y + z) = 0`, because `rho z ≠ 0` and `phi (y + z) ≠ 0` would put
`s = y + z ∈ tsupport phi` and `s - z = y ∈ K`. -/
theorem test_transform_integrand_eq_zero_of_not_mem_collar
    (phi : SpatialPoint → ℝ)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K)
    (a : ℝ) (ha : 0 < a) (haa : a ≤ a0)
    (y : SpatialPoint) (hy : y ∉ K) (z : SpatialPoint) :
    let rho : SpatialPoint → ℝ := fun z : SpatialPoint => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    rho z * phi (y + z) = 0 := by
  intro rho
  by_cases hrho : rho z = 0
  · rw [hrho, zero_mul]
  · by_cases hphiyz : phi (y + z) = 0
    · rw [hphiyz, mul_zero]
    · exfalso
      have hs : y + z ∈ tsupport phi := subset_tsupport phi hphiyz
      have hmem : (y + z) - z ∈ K :=
        sub_mem_collar_of_scaled_profile_ne_zero phi a0 ha0 K hcollar a ha haa (y + z) hs z hrho
      rw [add_sub_cancel_right] at hmem
      exact hy hmem

/-- If `y ∉ K`, the test transform `Tphi y = ∫ z, rho z * phi (y + z)` vanishes. -/
theorem test_transform_eq_zero_of_not_mem_collar
    (phi : SpatialPoint → ℝ)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K)
    (a : ℝ) (ha : 0 < a) (haa : a ≤ a0)
    (y : SpatialPoint) (hy : y ∉ K) :
    let rho : SpatialPoint → ℝ := fun z : SpatialPoint => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let Tphi : SpatialPoint → ℝ := fun y => ∫ z, rho z * phi (y + z)
    Tphi y = 0 := by
  intro rho Tphi
  have hzero : (fun z : SpatialPoint => rho z * phi (y + z)) = fun _ => 0 := by
    funext z
    exact test_transform_integrand_eq_zero_of_not_mem_collar phi a0 ha0 K hcollar a ha haa y hy z
  dsimp only [Tphi]
  rw [hzero, integral_zero]

/-- Everywhere pointwise equality `g y * Tphi y = gK y * Tphi y` (Written1031 Lemma 6.3). -/
theorem raw_g_mul_Tphi_eq_truncated
    (g : SpatialPoint → ℝ) (phi : SpatialPoint → ℝ)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K)
    (a : ℝ) (ha : 0 < a) (haa : a ≤ a0)
    (y : SpatialPoint) :
    let rho : SpatialPoint → ℝ := fun z : SpatialPoint => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let gK : SpatialPoint → ℝ := K.indicator g
    let Tphi : SpatialPoint → ℝ := fun y => ∫ z, rho z * phi (y + z)
    g y * Tphi y = gK y * Tphi y := by
  intro rho gK Tphi
  by_cases hy : y ∈ K
  · dsimp only [gK]
    rw [Set.indicator_of_mem hy]
  · have hT0 : Tphi y = 0 :=
      test_transform_eq_zero_of_not_mem_collar phi a0 ha0 K hcollar a ha haa y hy
    rw [hT0, mul_zero, mul_zero]

theorem local_truncation_test_pairing
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hcompact : HasCompactSupport phi) (hsupp : tsupport phi ⊆ Omega)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint)
    (hK : IsCompact K) (hKOmega : K ⊆ Omega)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K)
    (a : ℝ) (ha : 0 < a) (haa : a ≤ a0) :
    let rho : SpatialPoint → ℝ := fun z : SpatialPoint => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let gK : SpatialPoint → ℝ := K.indicator g
    let u : SpatialPoint → ℝ := fun x => ∫ z, rho z * g (x - z)
    let uK : SpatialPoint → ℝ := fun x => ∫ z, rho z * gK (x - z)
    let Tphi : SpatialPoint → ℝ := fun y => ∫ z, rho z * phi (y + z)
    Integrable gK volume ∧
    (∀ x ∈ tsupport phi,
      (∀ z, rho z * g (x - z) = rho z * gK (x - z)) ∧
      Integrable (fun z => rho z * g (x - z)) volume ∧ u x = uK x) ∧
    (∀ y, g y * Tphi y = gK y * Tphi y) ∧
    Integrable (fun x => u x * phi x) volume ∧
    Integrable (fun y => g y * Tphi y) volume ∧
    (∫ x, u x * phi x) = ∫ y, g y * Tphi y := by
  have _ := hOmega
  have _ := hsupp
  intro rho gK u uK Tphi
  have hgK : Integrable gK volume :=
    truncated_indicator_integrable Omega g hg K hK hKOmega
  have hfub :=
    KerRealMollifierTestFubini1065.mollifier_test_pairing_fubini a ha gK hgK phi hphi hcompact
  have hu_phi_eq : (fun x : SpatialPoint => uK x * phi x) = (fun x : SpatialPoint => u x * phi x) := by
    funext x
    exact (raw_u_mul_phi_eq_truncated g phi a0 ha0 K hcollar a ha haa x).symm
  have hg_Tphi_eq : (fun y : SpatialPoint => gK y * Tphi y) = (fun y : SpatialPoint => g y * Tphi y) := by
    funext y
    exact (raw_g_mul_Tphi_eq_truncated g phi a0 ha0 K hcollar a ha haa y).symm
  have hu_phi_int : Integrable (fun x : SpatialPoint => u x * phi x) volume := by
    have h := hfub.2.2.1
    rwa [hu_phi_eq] at h
  have hg_Tphi_int : Integrable (fun y : SpatialPoint => g y * Tphi y) volume := by
    have h := hfub.2.2.2.1
    rwa [hg_Tphi_eq] at h
  have hpair_eq : (∫ x : SpatialPoint, u x * phi x) = ∫ y : SpatialPoint, g y * Tphi y := by
    have h := hfub.2.2.2.2
    rwa [congrArg (fun f : SpatialPoint → ℝ => ∫ x : SpatialPoint, f x) hu_phi_eq,
      congrArg (fun f : SpatialPoint → ℝ => ∫ y : SpatialPoint, f y) hg_Tphi_eq] at h
  refine ⟨hgK, ?_, ?_, hu_phi_int, hg_Tphi_int, hpair_eq⟩
  · intro x hx
    exact ⟨fun z => raw_integrand_eq_truncated_on_tsupport g phi a0 ha0 K hcollar a ha haa x hx z,
      raw_integrand_integrable_on_tsupport Omega g hg phi a0 ha0 K hK hKOmega hcollar a ha haa x hx,
      raw_convolution_eq_truncated_on_tsupport g phi a0 ha0 K hcollar a ha haa x hx⟩
  · intro y
    exact raw_g_mul_Tphi_eq_truncated g phi a0 ha0 K hcollar a ha haa y
end KerRealLocalTruncationPairing1070
