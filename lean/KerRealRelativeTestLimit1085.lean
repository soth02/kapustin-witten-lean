import KerRealLocalPairingError1073
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices MeasureTheory Set
open scoped ContDiff
namespace KerRealRelativeTestLimit1085

/-- Nonnegativity of the compact-collar truncated `L¹` integral `L = ∫ x, |K.indicator g x|`
on `SpatialPoint = Fin 3 → ℝ` with coordinate product Lebesgue measure `volume`. -/
theorem truncated_abs_integral_nonneg
    (g : SpatialPoint → ℝ) (K : Set SpatialPoint) :
    0 ≤ ∫ x : SpatialPoint, |K.indicator g x| :=
  integral_nonneg fun x => abs_nonneg (K.indicator g x)

/-- First discriminating test (Written1031 §6): for any `g`, `K`, and `0 < tau`,
putting `L = ∫ x, |K.indicator g x|` gives `0 ≤ L`, `0 < L + 1`, and `0 < tau / (L + 1)`
before any scale `a` or uniform-continuity radius `d` is chosen. -/
theorem relative_eta_pos
    (g : SpatialPoint → ℝ) (K : Set SpatialPoint) (tau : ℝ) (htau : 0 < tau) :
    let L : ℝ := ∫ x : SpatialPoint, |K.indicator g x|
    0 ≤ L ∧ 0 < L + 1 ∧ 0 < tau / (L + 1) := by
  intro L
  have hL : 0 ≤ L := truncated_abs_integral_nonneg g K
  have hL1 : 0 < L + 1 := by linarith
  exact ⟨hL, hL1, div_pos htau hL1⟩

/-- Boundary case `L = 0` of the relative tolerance `eta = tau / (L + 1)`: when `L = 0`,
`eta = tau` and `eta * ma * 0 = 0` for arbitrary `tau` and `ma`. -/
theorem eta_mul_mass_mul_zero_eq_zero (tau ma : ℝ) :
    (tau / ((0 : ℝ) + 1)) * ma * 0 = 0 ∧ tau / ((0 : ℝ) + 1) = tau := by
  constructor <;> ring

/-- Arithmetic epsilon-adapter inequality (Written1031 §6): for `0 < tau`, `0 ≤ L`,
and `0 ≤ ma`, `(tau / (L + 1)) * ma * L ≤ tau * ma`, proved via the exact remainder identity
`tau * ma - (tau / (L + 1)) * ma * L = (tau / (L + 1)) * ma ≥ 0`. -/
theorem eta_mul_mass_mul_L_le_tau_mul_mass
    (tau L ma : ℝ) (htau : 0 < tau) (hL : 0 ≤ L) (hma : 0 ≤ ma) :
    (tau / (L + 1)) * ma * L ≤ tau * ma := by
  have hL1_pos : 0 < L + 1 := by linarith
  have hL1_ne : L + 1 ≠ 0 := hL1_pos.ne'
  have h_ident : tau * ma - (tau / (L + 1)) * ma * L = (tau / (L + 1)) * ma := by
    calc
      tau * ma - (tau / (L + 1)) * ma * L
          = (tau / (L + 1)) * (L + 1) * ma - (tau / (L + 1)) * ma * L := by
            rw [div_mul_cancel₀ tau hL1_ne]
      _ = (tau / (L + 1)) * ma := by ring
  have h_rem_nonneg : 0 ≤ (tau / (L + 1)) * ma :=
    mul_nonneg (div_nonneg htau.le hL1_pos.le) hma
  linarith

/-- Retained exact integral-difference identity (Written1031 Theorem 6.2 / `1073`):
`(∫ x, u x * phi x) - ma * (∫ x, g x * phi x) = ∫ y, gK y * (Tphi y - ma * phi y)`
for every admissible tuple `(Omega, g, phi, a0, K)` and scale `0 < a ≤ a0`. -/
theorem pairing_sub_mass_mul_eq_integral1085
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hphiC : HasCompactSupport phi) (hphiO : tsupport phi ⊆ Omega)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint) (hK : IsCompact K)
    (hKO : K ⊆ Omega)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K)
    (a : ℝ) (ha : 0 < a) (haa : a ≤ a0) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let gK : SpatialPoint → ℝ := K.indicator g
    let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * g (x - z)
    let Tphi : SpatialPoint → ℝ := fun y => ∫ z : SpatialPoint, rho z * phi (y + z)
    let ma : ℝ := ∫ z : SpatialPoint, rho z
    (∫ x : SpatialPoint, u x * phi x) - ma * (∫ x : SpatialPoint, g x * phi x) =
      ∫ y : SpatialPoint, gK y * (Tphi y - ma * phi y) := by
  intro rho gK u Tphi ma
  exact KerRealLocalPairingError1073.pairing_sub_mass_mul_eq_integral
    Omega hOmega g hg phi hphi hphiC hphiO a0 ha0 K hK hKO hcollar a ha haa

/-- Scale-`a` passage from the `1073` raw pairing error bound at `eta = tau / (L + 1)` to the
mass-relative bound `|(∫ x, u x * phi x) - ma * (∫ x, g x * phi x)| ≤ tau * ma`, using
`KerRealLocalPairingError1073.scaled_mass_nonneg` (`0 ≤ ma`) and `eta_mul_mass_mul_L_le_tau_mul_mass`. -/
theorem abs_pairing_sub_mass_mul_le_tau_mul_mass
    (g : SpatialPoint → ℝ) (phi : SpatialPoint → ℝ) (K : Set SpatialPoint)
    (tau : ℝ) (htau : 0 < tau) (a : ℝ) (ha : 0 < a)
    (h1073_bound :
      let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
        KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
      let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * g (x - z)
      let ma : ℝ := ∫ z : SpatialPoint, rho z
      let L : ℝ := ∫ x : SpatialPoint, |K.indicator g x|
      |(∫ x : SpatialPoint, u x * phi x) - ma * (∫ x : SpatialPoint, g x * phi x)| ≤
        (tau / (L + 1)) * ma * L) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * g (x - z)
    let ma : ℝ := ∫ z : SpatialPoint, rho z
    |(∫ x : SpatialPoint, u x * phi x) - ma * (∫ x : SpatialPoint, g x * phi x)| ≤
      tau * ma := by
  intro rho u ma
  let L : ℝ := ∫ x : SpatialPoint, |K.indicator g x|
  have hL_nn : 0 ≤ L := truncated_abs_integral_nonneg g K
  have hma_nn : 0 ≤ ma := KerRealLocalPairingError1073.scaled_mass_nonneg a ha
  have hstep : (tau / (L + 1)) * ma * L ≤ tau * ma :=
    eta_mul_mass_mul_L_le_tau_mul_mass tau L ma htau hL_nn hma_nn
  exact le_trans h1073_bound hstep

/-- Coupled integral-difference identity and mass-relative bound at scale `0 < a ≤ a0`. -/
theorem difference_identity_and_relative_bound
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hphiC : HasCompactSupport phi) (hphiO : tsupport phi ⊆ Omega)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint) (hK : IsCompact K)
    (hKO : K ⊆ Omega)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K)
    (tau : ℝ) (htau : 0 < tau) (a : ℝ) (ha : 0 < a) (haa : a ≤ a0)
    (h1073_bound :
      let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
        KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
      let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * g (x - z)
      let ma : ℝ := ∫ z : SpatialPoint, rho z
      let L : ℝ := ∫ x : SpatialPoint, |K.indicator g x|
      |(∫ x : SpatialPoint, u x * phi x) - ma * (∫ x : SpatialPoint, g x * phi x)| ≤
        (tau / (L + 1)) * ma * L) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let gK : SpatialPoint → ℝ := K.indicator g
    let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * g (x - z)
    let Tphi : SpatialPoint → ℝ := fun y => ∫ z : SpatialPoint, rho z * phi (y + z)
    let ma : ℝ := ∫ z : SpatialPoint, rho z
    ((∫ x : SpatialPoint, u x * phi x) - ma * (∫ x : SpatialPoint, g x * phi x) =
      ∫ y : SpatialPoint, gK y * (Tphi y - ma * phi y)) ∧
    |(∫ x : SpatialPoint, u x * phi x) - ma * (∫ x : SpatialPoint, g x * phi x)| ≤
      tau * ma := by
  intro rho gK u Tphi ma
  exact ⟨pairing_sub_mass_mul_eq_integral1085
      Omega hOmega g hg phi hphi hphiC hphiO a0 ha0 K hK hKO hcollar a ha haa,
    abs_pairing_sub_mass_mul_le_tau_mul_mass g phi K tau htau a ha h1073_bound⟩

theorem relative_test_limit
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hphiC : HasCompactSupport phi) (hphiO : tsupport phi ⊆ Omega)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint) (hK : IsCompact K)
    (hKO : K ⊆ Omega)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K)
    (tau : ℝ) (htau : 0 < tau) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : ℝ, 0 < a → a ≤ a0 → a < d →
      let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
        KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
      let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * g (x - z)
      let ma : ℝ := ∫ z : SpatialPoint, rho z
      Integrable (fun x => u x * phi x) volume ∧
      Integrable (fun x => g x * phi x) volume ∧
      |(∫ x : SpatialPoint, u x * phi x) - ma * (∫ x : SpatialPoint, g x * phi x)| ≤
        tau * ma := by
  let L : ℝ := ∫ x : SpatialPoint, |K.indicator g x|
  have heta_pos : 0 < tau / (L + 1) := (relative_eta_pos g K tau htau).2.2
  obtain ⟨d, hd, h1073⟩ :=
    KerRealLocalPairingError1073.local_pairing_error
      Omega hOmega g hg phi hphi hphiC hphiO a0 ha0 K hK hKO hcollar (tau / (L + 1)) heta_pos
  refine ⟨d, hd, fun a ha haa had => ?_⟩
  have hscale := h1073 a ha haa had
  exact ⟨hscale.1, hscale.2.1,
    abs_pairing_sub_mass_mul_le_tau_mul_mass g phi K tau htau a ha hscale.2.2⟩
end KerRealRelativeTestLimit1085
