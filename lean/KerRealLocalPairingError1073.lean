import KerRealLocalTruncationPairing1070
import KerRealUniformTestError1070
import KerRealPoissonTestProducts1050
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices MeasureTheory Set
open scoped ContDiff
namespace KerRealLocalPairingError1073

/-- First discriminating test (Written1031 §6): evaluating the collar condition `hcollar`
at `w = 0` (`‖0‖ = 0 ≤ 2 * a0` for `0 < a0`) yields `tsupport phi ⊆ K`. -/
theorem tsupport_subset_collar
    (phi : SpatialPoint → ℝ) (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K) :
    tsupport phi ⊆ K := by
  intro s hs
  have hw0 : ‖(0 : SpatialPoint)‖ ≤ 2 * a0 := by
    rw [norm_zero]
    linarith
  have hmem : s + 0 ∈ K := hcollar s hs 0 hw0
  rwa [add_zero] at hmem

/-- Written1031 Lemma 6.1: `K.indicator g x * phi x = g x * phi x` pointwise for every
`x : SpatialPoint`, since `phi x = 0` outside `tsupport phi ⊆ K`. -/
theorem truncated_mul_phi_eq_raw_mul_phi
    (g : SpatialPoint → ℝ) (phi : SpatialPoint → ℝ)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K)
    (x : SpatialPoint) :
    K.indicator g x * phi x = g x * phi x := by
  by_cases hphix : phi x = 0
  · rw [hphix, mul_zero, mul_zero]
  · have hx_supp : x ∈ tsupport phi := subset_tsupport phi hphix
    have hxK : x ∈ K := tsupport_subset_collar phi a0 ha0 K hcollar hx_supp
    rw [Set.indicator_of_mem hxK]

/-- Genuine Bochner integrability of both `g * phi` and `K.indicator g * phi`, and equality
of their integrals, combining `KerRealPoissonTestProducts1050.integrable_mul_of_tsupport_subset1050`
with `truncated_mul_phi_eq_raw_mul_phi`. -/
theorem raw_and_truncated_mul_phi_integrable
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hphiC : HasCompactSupport phi) (hphiO : tsupport phi ⊆ Omega)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K) :
    let gK : SpatialPoint → ℝ := K.indicator g
    Integrable (fun x => g x * phi x) volume ∧
    Integrable (fun x => gK x * phi x) volume ∧
    (∫ x : SpatialPoint, g x * phi x) = ∫ x : SpatialPoint, gK x * phi x := by
  intro gK
  have hgphi : Integrable (fun x => g x * phi x) volume :=
    KerRealPoissonTestProducts1050.integrable_mul_of_tsupport_subset1050
      Omega hOmega g phi hg hphi.continuous hphiC hphiO
  have hfun : (fun x : SpatialPoint => gK x * phi x) = (fun x : SpatialPoint => g x * phi x) := by
    funext x
    exact truncated_mul_phi_eq_raw_mul_phi g phi a0 ha0 K hcollar x
  have hgKphi : Integrable (fun x => gK x * phi x) volume := by
    rwa [hfun]
  have hint_eq : (∫ x : SpatialPoint, g x * phi x) = ∫ x : SpatialPoint, gK x * phi x :=
    congrArg (fun f : SpatialPoint → ℝ => ∫ x : SpatialPoint, f x) hfun.symm
  exact ⟨hgphi, hgKphi, hint_eq⟩

/-- Transfer from `KerRealLocalTruncationPairing1070.local_truncation_test_pairing` at the same
`(phi, a, g, K)`: `gK = K.indicator g`, `u * phi`, and `gK * Tphi` are genuinely `Integrable`,
and `(∫ x, u x * phi x) = ∫ y, gK y * Tphi y`. -/
theorem truncated_mul_Tphi_integrable_and_pairing_eq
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
    Integrable gK volume ∧
    Integrable (fun x => u x * phi x) volume ∧
    Integrable (fun y => gK y * Tphi y) volume ∧
    (∫ x : SpatialPoint, u x * phi x) = ∫ y : SpatialPoint, gK y * Tphi y := by
  intro rho gK u Tphi
  have htrunc := KerRealLocalTruncationPairing1070.local_truncation_test_pairing
    Omega hOmega g hg phi hphi hphiC hphiO a0 ha0 K hK hKO hcollar a ha haa
  have hfun : (fun y : SpatialPoint => g y * Tphi y) = (fun y : SpatialPoint => gK y * Tphi y) := by
    funext y
    exact htrunc.2.2.1 y
  have hgKTphi : Integrable (fun y => gK y * Tphi y) volume := by
    have h := htrunc.2.2.2.2.1
    rwa [hfun] at h
  have hpair : (∫ x : SpatialPoint, u x * phi x) = ∫ y : SpatialPoint, gK y * Tphi y := by
    have h := htrunc.2.2.2.2.2
    rwa [congrArg (fun f : SpatialPoint → ℝ => ∫ y : SpatialPoint, f y) hfun] at h
  exact ⟨htrunc.1, htrunc.2.2.2.1, hgKTphi, hpair⟩

/-- Integral-difference identity (Written1031 Theorem 6.2): using genuine Bochner integrability of
both `gK * Tphi` and `ma * (gK * phi)`,
`(∫ x, u x * phi x) - ma * (∫ x, g x * phi x) = ∫ y, gK y * (Tphi y - ma * phi y)`. -/
theorem pairing_sub_mass_mul_eq_integral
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
  have htrunc := truncated_mul_Tphi_integrable_and_pairing_eq
    Omega hOmega g hg phi hphi hphiC hphiO a0 ha0 K hK hKO hcollar a ha haa
  have hprod := raw_and_truncated_mul_phi_integrable
    Omega hOmega g hg phi hphi hphiC hphiO a0 ha0 K hcollar
  have hgKTphi_int : Integrable (fun y : SpatialPoint => gK y * Tphi y) volume := htrunc.2.2.1
  have hma_gKphi_int : Integrable (fun y : SpatialPoint => ma * (gK y * phi y)) volume :=
    hprod.2.1.const_mul ma
  calc
    (∫ x : SpatialPoint, u x * phi x) - ma * (∫ x : SpatialPoint, g x * phi x)
        = (∫ y : SpatialPoint, gK y * Tphi y) - ma * (∫ y : SpatialPoint, gK y * phi y) := by
          rw [htrunc.2.2.2, hprod.2.2]
    _ = (∫ y : SpatialPoint, gK y * Tphi y) - ∫ y : SpatialPoint, ma * (gK y * phi y) := by
          rw [← integral_const_mul ma (fun y : SpatialPoint => gK y * phi y)]
    _ = ∫ y : SpatialPoint, (gK y * Tphi y - ma * (gK y * phi y)) :=
          (integral_sub hgKTphi_int hma_gKphi_int).symm
    _ = ∫ y : SpatialPoint, gK y * (Tphi y - ma * phi y) := by
          congr 1; funext y; ring

/-- Nonnegativity `0 ≤ ma` of the actual scale-dependent kernel mass `ma = ∫ z, rho z` for `0 < a`,
derived from `KerRealScaledProfileValues1059.scaled_profile_nonneg` via `integral_nonneg`. -/
theorem scaled_mass_nonneg (a : ℝ) (ha : 0 < a) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    0 ≤ ∫ z : SpatialPoint, rho z := by
  intro rho
  exact integral_nonneg fun z => KerRealScaledProfileValues1059.scaled_profile_nonneg a ha z

/-- Pointwise domination `|gK y * (Tphi y - ma * phi y)| ≤ eta * ma * |gK y|` together with
`0 ≤ ma` and `0 ≤ eta * ma`, for `0 < eta` and `0 < a`. -/
theorem abs_truncated_mul_error_le
    (g : SpatialPoint → ℝ) (phi : SpatialPoint → ℝ) (K : Set SpatialPoint)
    (eta : ℝ) (heta : 0 < eta) (a : ℝ) (ha : 0 < a)
    (y : SpatialPoint)
    (herr :
      let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
        KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
      let Tphi : SpatialPoint → ℝ := fun y => ∫ z : SpatialPoint, rho z * phi (y + z)
      |Tphi y - (∫ z : SpatialPoint, rho z) * phi y| ≤ eta * (∫ z : SpatialPoint, rho z)) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let gK : SpatialPoint → ℝ := K.indicator g
    let Tphi : SpatialPoint → ℝ := fun y => ∫ z : SpatialPoint, rho z * phi (y + z)
    let ma : ℝ := ∫ z : SpatialPoint, rho z
    0 ≤ ma ∧ 0 ≤ eta * ma ∧ |gK y * (Tphi y - ma * phi y)| ≤ eta * ma * |gK y| := by
  intro rho gK Tphi ma
  have hma_nn : 0 ≤ ma := scaled_mass_nonneg a ha
  have heta_ma_nn : 0 ≤ eta * ma := mul_nonneg heta.le hma_nn
  refine ⟨hma_nn, heta_ma_nn, ?_⟩
  calc
    |gK y * (Tphi y - ma * phi y)|
        = |gK y| * |Tphi y - ma * phi y| := abs_mul _ _
    _ ≤ |gK y| * (eta * ma) := mul_le_mul_of_nonneg_left herr (abs_nonneg (gK y))
    _ = eta * ma * |gK y| := by ring

/-- Integrated finite-scale raw-data pairing error bound
`|(∫ x, u x * phi x) - ma * (∫ x, g x * phi x)| ≤ eta * ma * (∫ x, |K.indicator g x|)`
under the uniform test-oscillation bound at scale `a`. -/
theorem abs_pairing_sub_mass_mul_le
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hphiC : HasCompactSupport phi) (hphiO : tsupport phi ⊆ Omega)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint) (hK : IsCompact K)
    (hKO : K ⊆ Omega)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K)
    (eta : ℝ) (heta : 0 < eta)
    (a : ℝ) (ha : 0 < a) (haa : a ≤ a0)
    (herr :
      let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
        KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
      let Tphi : SpatialPoint → ℝ := fun y => ∫ z : SpatialPoint, rho z * phi (y + z)
      ∀ y : SpatialPoint,
        |Tphi y - (∫ z : SpatialPoint, rho z) * phi y| ≤ eta * (∫ z : SpatialPoint, rho z)) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * g (x - z)
    let ma : ℝ := ∫ z : SpatialPoint, rho z
    |(∫ x : SpatialPoint, u x * phi x) - ma * (∫ x : SpatialPoint, g x * phi x)| ≤
      eta * ma * (∫ x : SpatialPoint, |K.indicator g x|) := by
  intro rho u ma
  let gK : SpatialPoint → ℝ := K.indicator g
  let Tphi : SpatialPoint → ℝ := fun y => ∫ z : SpatialPoint, rho z * phi (y + z)
  have hdiff :
      (∫ x : SpatialPoint, u x * phi x) - ma * (∫ x : SpatialPoint, g x * phi x) =
        ∫ y : SpatialPoint, gK y * (Tphi y - ma * phi y) :=
    pairing_sub_mass_mul_eq_integral
      Omega hOmega g hg phi hphi hphiC hphiO a0 ha0 K hK hKO hcollar a ha haa
  have hgK : Integrable gK volume :=
    KerRealLocalTruncationPairing1070.truncated_indicator_integrable Omega g hg K hK hKO
  have hgK_abs : Integrable (fun y : SpatialPoint => |gK y|) volume := by
    simpa only [Real.norm_eq_abs] using hgK.norm
  have hdom_int : Integrable (fun y : SpatialPoint => eta * ma * |gK y|) volume :=
    hgK_abs.const_mul (eta * ma)
  have hbound :
      ‖∫ y : SpatialPoint, gK y * (Tphi y - ma * phi y)‖ ≤
        ∫ y : SpatialPoint, eta * ma * |gK y| := by
    refine norm_integral_le_of_norm_le hdom_int (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_truncated_mul_error_le g phi K eta heta a ha y (herr y)).2.2
  rw [hdiff, ← Real.norm_eq_abs, ← integral_const_mul (eta * ma) (fun x : SpatialPoint => |gK x|)]
  exact hbound

theorem local_pairing_error
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hphiC : HasCompactSupport phi) (hphiO : tsupport phi ⊆ Omega)
    (a0 : ℝ) (ha0 : 0 < a0) (K : Set SpatialPoint) (hK : IsCompact K)
    (hKO : K ⊆ Omega)
    (hcollar : ∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : ℝ, 0 < a → a ≤ a0 → a < d →
      let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
        KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
      let u : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, rho z * g (x - z)
      let ma : ℝ := ∫ z : SpatialPoint, rho z
      Integrable (fun x => u x * phi x) volume ∧
      Integrable (fun x => g x * phi x) volume ∧
      |(∫ x : SpatialPoint, u x * phi x) - ma * (∫ x : SpatialPoint, g x * phi x)| ≤
        eta * ma * (∫ x : SpatialPoint, |K.indicator g x|) := by
  obtain ⟨d, hd, hunif⟩ := KerRealUniformTestError1070.uniform_test_error phi hphi hphiC eta heta
  have hgphi : Integrable (fun x => g x * phi x) volume :=
    (raw_and_truncated_mul_phi_integrable Omega hOmega g hg phi hphi hphiC hphiO a0 ha0 K hcollar).1
  refine ⟨d, hd, fun a ha haa had => ?_⟩
  have htrunc := truncated_mul_Tphi_integrable_and_pairing_eq
    Omega hOmega g hg phi hphi hphiC hphiO a0 ha0 K hK hKO hcollar a ha haa
  have herr := (hunif a ha had).2
  exact ⟨htrunc.2.1, hgphi,
    abs_pairing_sub_mass_mul_le
      Omega hOmega g hg phi hphi hphiC hphiO a0 ha0 K hK hKO hcollar eta heta a ha haa herr⟩
end KerRealLocalPairingError1073
