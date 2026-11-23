import KerRealRelativeTestLimit1085
import KerRealScaledProfileMass1056
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ContDiff Topology
namespace KerRealNormalizedTestPairing1087

/-- Definitional identification of the `1085`/`1087` scaled kernel `rho a` with
`KerRealScaledProfileMass1056.rho1056 a` on `SpatialPoint = Fin 3 → ℝ`. -/
theorem rho_eq_rho1056 (a : ℝ) :
    (fun z : SpatialPoint => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)) =
    KerRealScaledProfileMass1056.rho1056 a :=
  rfl

/-- Strict positivity `0 < m` of the fixed profile mass
`m = ∫ z : SpatialPoint, profile1045 (radialQ z)`, derived from the explicitly accepted child
`KerRealScaledProfileMass1056.scaled_profile_mass` at scale `a = 1 > 0`. -/
theorem fixed_mass_pos :
    let m : ℝ := ∫ z : SpatialPoint,
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z)
    0 < m := by
  intro m
  have h1 := KerRealScaledProfileMass1056.scaled_profile_mass 1 one_pos
  change 0 < ∫ z : SpatialPoint,
    KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z)
  rw [← h1.2.1]
  exact h1.2.2

/-- For every `0 < a`, the explicitly accepted child `KerRealScaledProfileMass1056.scaled_profile_mass`
supplies genuine kernel integrability `Integrable (rho a) volume`, scale-mass preservation
`∫ z, rho a z = m`, and strict positivity `0 < m`. -/
theorem scaled_mass_eq_fixed_mass_and_pos (a : ℝ) (ha : 0 < a) :
    let m : ℝ := ∫ z : SpatialPoint,
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z)
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    Integrable rho volume ∧ (∫ z : SpatialPoint, rho z) = m ∧ 0 < m := by
  intro m rho
  have h := KerRealScaledProfileMass1056.scaled_profile_mass a ha
  exact ⟨h.1, h.2.1, fixed_mass_pos⟩

/-- Pointwise rewrite of the normalized convolution `v a x = ∫ z, (rho a z / m) * g (x - z)`
as `m⁻¹` times the raw convolution `u a x = ∫ z, rho a z * g (x - z)` via
`MeasureTheory.integral_const_mul`. -/
theorem normalized_conv_eq_inv_mass_mul_raw_conv
    (g : SpatialPoint → ℝ) (a : ℝ) (x : SpatialPoint) :
    let m : ℝ := ∫ z : SpatialPoint,
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z)
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * g (x - z)
    let v : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, (rho z / m) * g (x - z)
    v x = m⁻¹ * u x := by
  intro m rho u v
  change (∫ z : SpatialPoint, (rho z / m) * g (x - z)) =
    m⁻¹ * (∫ z : SpatialPoint, rho z * g (x - z))
  have hfun :
      (fun z : SpatialPoint => (rho z / m) * g (x - z)) =
        (fun z : SpatialPoint => m⁻¹ * (rho z * g (x - z))) := by
    funext z
    rw [div_eq_inv_mul, mul_assoc]
  rw [hfun, MeasureTheory.integral_const_mul]

/-- Constant-scaling transfer of genuine pairing integrability and test-pairing integral from the
raw convolution `u a` to the normalized convolution `v a`:
`v a x * phi x = m⁻¹ * (u a x * phi x)`, `Integrable (u a * phi) → Integrable (v a * phi)` via
`MeasureTheory.Integrable.const_mul`, and `∫ x, v a x * phi x = m⁻¹ * ∫ x, u a x * phi x` via
`MeasureTheory.integral_const_mul`. -/
theorem normalized_pairing_integrable_and_integral_eq
    (g phi : SpatialPoint → ℝ) (a : ℝ) :
    let m : ℝ := ∫ z : SpatialPoint,
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z)
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * g (x - z)
    let v : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, (rho z / m) * g (x - z)
    ((fun x : SpatialPoint => v x * phi x) =
      (fun x : SpatialPoint => m⁻¹ * (u x * phi x))) ∧
    (Integrable (fun x => u x * phi x) volume →
      Integrable (fun x => v x * phi x) volume) ∧
    ((∫ x : SpatialPoint, v x * phi x) =
      m⁻¹ * (∫ x : SpatialPoint, u x * phi x)) := by
  intro m rho u v
  have hpt :
      (fun x : SpatialPoint => v x * phi x) =
        (fun x : SpatialPoint => m⁻¹ * (u x * phi x)) := by
    funext x
    have hv : v x = m⁻¹ * u x := normalized_conv_eq_inv_mass_mul_raw_conv g a x
    rw [hv, mul_assoc]
  refine ⟨hpt, ?_, ?_⟩
  · intro hu
    rw [hpt]
    exact hu.const_mul m⁻¹
  · rw [hpt, MeasureTheory.integral_const_mul]

/-- Scalar normalization algebra: for `0 < m` and `|U - m * G| ≤ tau * m`,
`|(m⁻¹ * U) - G| = m⁻¹ * |U - m * G|` and `|(m⁻¹ * U) - G| ≤ tau`. -/
theorem inv_mass_mul_sub_abs_le
    (m U G tau : ℝ) (hm : 0 < m) (hrel : |U - m * G| ≤ tau * m) :
    |(m⁻¹ * U) - G| = m⁻¹ * |U - m * G| ∧ |(m⁻¹ * U) - G| ≤ tau := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hinv_pos : 0 < m⁻¹ := inv_pos.mpr hm
  have hsub : (m⁻¹ * U) - G = m⁻¹ * (U - m * G) := by
    calc
      (m⁻¹ * U) - G = (m⁻¹ * U) - (m⁻¹ * m) * G := by rw [inv_mul_cancel₀ hm_ne, one_mul]
      _ = m⁻¹ * (U - m * G) := by ring
  have habs : |(m⁻¹ * U) - G| = m⁻¹ * |U - m * G| := by
    rw [hsub, abs_mul, abs_of_pos hinv_pos]
  have hle : |(m⁻¹ * U) - G| ≤ tau := by
    rw [habs]
    calc
      m⁻¹ * |U - m * G| ≤ m⁻¹ * (tau * m) :=
        mul_le_mul_of_nonneg_left hrel hinv_pos.le
      _ = tau * (m⁻¹ * m) := by ring
      _ = tau := by rw [inv_mul_cancel₀ hm_ne, mul_one]
  exact ⟨habs, hle⟩

/-- Scale-`a` passage (`0 < a`) from the `1085` mass-relative bound
`|(∫ x, u a x * phi x) - ma * (∫ x, g x * phi x)| ≤ tau * ma` and the `1056` scale-mass identity
`ma = m > 0` to the normalized pairing error bound
`|(∫ x, v a x * phi x) - (∫ x, g x * phi x)| ≤ tau`. -/
theorem normalized_pairing_abs_sub_le_of_relative_bound
    (g phi : SpatialPoint → ℝ) (tau a : ℝ) (ha : 0 < a)
    (h1085 :
      let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
        KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
      let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * g (x - z)
      let ma : ℝ := ∫ z : SpatialPoint, rho z
      |(∫ x : SpatialPoint, u x * phi x) - ma * (∫ x : SpatialPoint, g x * phi x)| ≤
        tau * ma) :
    let m : ℝ := ∫ z : SpatialPoint,
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z)
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let v : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, (rho z / m) * g (x - z)
    |(∫ x : SpatialPoint, v x * phi x) - (∫ x : SpatialPoint, g x * phi x)| ≤ tau := by
  intro m rho v
  let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * g (x - z)
  let ma : ℝ := ∫ z : SpatialPoint, rho z
  have hmass := scaled_mass_eq_fixed_mass_and_pos a ha
  have hma_eq : ma = m := hmass.2.1
  have hm_pos : 0 < m := hmass.2.2
  have hv_int :
      (∫ x : SpatialPoint, v x * phi x) = m⁻¹ * (∫ x : SpatialPoint, u x * phi x) :=
    (normalized_pairing_integrable_and_integral_eq g phi a).2.2
  have h1085_typed :
      |(∫ x : SpatialPoint, u x * phi x) - ma * (∫ x : SpatialPoint, g x * phi x)| ≤
        tau * ma := h1085
  have hrel_m :
      |(∫ x : SpatialPoint, u x * phi x) - m * (∫ x : SpatialPoint, g x * phi x)| ≤
        tau * m := by
    rw [← hma_eq]
    exact h1085_typed
  rw [hv_int]
  exact (inv_mass_mul_sub_abs_le m (∫ x : SpatialPoint, u x * phi x)
    (∫ x : SpatialPoint, g x * phi x) tau hm_pos hrel_m).2

theorem normalized_test_pairing_tendsto
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hphiC : HasCompactSupport phi) (hphiO : tsupport phi ⊆ Omega)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint) (hK : IsCompact K)
    (hKO : K ⊆ Omega)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K) :
    let m : ℝ := ∫ z : SpatialPoint,
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z)
    let rho : ℝ → SpatialPoint → ℝ := fun a z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let v : ℝ → SpatialPoint → ℝ := fun a x =>
      ∫ z : SpatialPoint, (rho a z / m) * g (x - z)
    0 < m ∧ Integrable (fun x => g x * phi x) volume ∧
      (∀ᶠ a : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        Integrable (fun x => v a x * phi x) volume) ∧
      Filter.Tendsto (fun a : ℝ => ∫ x : SpatialPoint, v a x * phi x)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (∫ x : SpatialPoint, g x * phi x)) := by
  intro m rho v
  have hm_pos : 0 < m := fixed_mass_pos
  obtain ⟨d1, hd1, hrel1⟩ :=
    KerRealRelativeTestLimit1085.relative_test_limit
      Omega hOmega g hg phi hphi hphiC hphiO a0 ha0 K hK hKO hcollar 1 zero_lt_one
  have ha1_pos : 0 < min a0 (d1 / 2) := lt_min ha0 (half_pos hd1)
  have ha1_le : min a0 (d1 / 2) ≤ a0 := min_le_left a0 (d1 / 2)
  have ha1_lt : min a0 (d1 / 2) < d1 :=
    lt_of_le_of_lt (min_le_right a0 (d1 / 2)) (half_lt_self hd1)
  have hgphi : Integrable (fun x => g x * phi x) volume :=
    (hrel1 (min a0 (d1 / 2)) ha1_pos ha1_le ha1_lt).2.1
  have hev_int :
      ∀ᶠ a : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        Integrable (fun x => v a x * phi x) volume := by
    have hmem : Set.Ioo (0 : ℝ) (min a0 d1) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (lt_min ha0 hd1)
    refine Filter.eventually_of_mem hmem ?_
    intro a ha_mem
    have ha_pos : 0 < a := ha_mem.1
    have ha_lt_min : a < min a0 d1 := ha_mem.2
    have ha_le_a0 : a ≤ a0 := (lt_min_iff.mp ha_lt_min).1.le
    have ha_lt_d1 : a < d1 := (lt_min_iff.mp ha_lt_min).2
    have hu_int := (hrel1 a ha_pos ha_le_a0 ha_lt_d1).1
    exact (normalized_pairing_integrable_and_integral_eq g phi a).2.1 hu_int
  have htendsto :
      Filter.Tendsto (fun a : ℝ => ∫ x : SpatialPoint, v a x * phi x)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (∫ x : SpatialPoint, g x * phi x)) := by
    rw [Metric.tendsto_nhds]
    intro eps heps
    have htau : 0 < eps / 2 := half_pos heps
    obtain ⟨d, hd, hrel⟩ :=
      KerRealRelativeTestLimit1085.relative_test_limit
        Omega hOmega g hg phi hphi hphiC hphiO a0 ha0 K hK hKO hcollar (eps / 2) htau
    have hmem : Set.Ioo (0 : ℝ) (min a0 d) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (lt_min ha0 hd)
    refine Filter.eventually_of_mem hmem ?_
    intro a ha_mem
    have ha_pos : 0 < a := ha_mem.1
    have ha_lt_min : a < min a0 d := ha_mem.2
    have ha_le_a0 : a ≤ a0 := (lt_min_iff.mp ha_lt_min).1.le
    have ha_lt_d : a < d := (lt_min_iff.mp ha_lt_min).2
    have hscale := (hrel a ha_pos ha_le_a0 ha_lt_d).2.2
    have hbound :
        |(∫ x : SpatialPoint, v a x * phi x) - (∫ x : SpatialPoint, g x * phi x)| ≤
          eps / 2 :=
      normalized_pairing_abs_sub_le_of_relative_bound g phi (eps / 2) a ha_pos hscale
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hbound (half_lt_self heps)
  exact ⟨hm_pos, hgphi, hev_int, htendsto⟩
end KerRealNormalizedTestPairing1087
