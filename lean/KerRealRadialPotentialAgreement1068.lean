import KerRealRadialAverageTail1065
import KerRealNamedPotentialIdentity1063
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace KerRealRadialPotentialAgreement1068

/-- First discriminator (part 1): arbitrary positive-`t` saturation application of
`KerRealRadialAverageTail1065.radial_average_mass_envelope` at scale `delta` with explicit local
`let` names. -/
theorem radialA_eq_limit_of_sq_le
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t)
    (hzero : 0 < b 0) (hright : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c delta t : ℝ) (hc : 0 < c) (hdelta : 0 < delta) (ht : 0 < t)
    (hdt : delta ^ 2 ≤ t) :
    let h : ℝ → ℝ → ℝ := fun a x => (a ^ 3)⁻¹ * b (x / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    KerRealRadialSolve1027.radialA (h delta) t =
      J / (4 * c * t * Real.sqrt t) := by
  dsimp only
  have hsat :
      KerRealRadialSolve1027.radialA
        (fun x : ℝ => (delta ^ 3)⁻¹ * b (x / delta ^ 2) / c) t =
        (∫ v in (0 : ℝ)..1, Real.sqrt v * b v) / (4 * c * t * Real.sqrt t) :=
    (KerRealRadialAverageTail1065.radial_average_mass_envelope
      b hb hnonneg hzero hright c delta t hc hdelta ht).2.2 hdt
  exact hsat

/-- First discriminator (part 2): for `0 < delta ≤ epsilon` and `delta ^ 2 ≤ s`, every
`t ∈ Set.uIcc s (epsilon ^ 2)` satisfies `delta ^ 2 ≤ t` and `0 < t` across BOTH endpoint orders
(`s ≤ epsilon ^ 2` and `epsilon ^ 2 ≤ s`). -/
theorem sq_le_and_pos_of_mem_uIcc
    (delta epsilon s t : ℝ) (hdelta : 0 < delta) (hde : delta ≤ epsilon)
    (hds : delta ^ 2 ≤ s) (ht : t ∈ Set.uIcc s (epsilon ^ 2)) :
    delta ^ 2 ≤ t ∧ 0 < t := by
  have hdelta_sq_pos : 0 < delta ^ 2 := sq_pos_of_pos hdelta
  have hde_sq : delta ^ 2 ≤ epsilon ^ 2 := by nlinarith
  rcases le_total s (epsilon ^ 2) with hse | hes
  · rw [Set.uIcc_of_le hse] at ht
    have hdt : delta ^ 2 ≤ t := hds.trans ht.1
    exact ⟨hdt, hdelta_sq_pos.trans_le hdt⟩
  · rw [Set.uIcc_of_ge hes] at ht
    have hdt : delta ^ 2 ≤ t := hde_sq.trans ht.1
    exact ⟨hdt, hdelta_sq_pos.trans_le hdt⟩

/-- Pointwise integrand identity on `Set.uIcc s (epsilon ^ 2)`: for every
`t ∈ Set.uIcc s (epsilon ^ 2)`,
`-radialA (fun x => h epsilon x - h delta x) t = J / (4 * c * t * √t) - radialA (h epsilon) t`. -/
theorem neg_radialA_sub_eq_limit_on_uIcc
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t)
    (hzero : 0 < b 0) (hright : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta s t : ℝ) (hc : 0 < c)
    (hdelta : 0 < delta) (hde : delta ≤ epsilon)
    (hds : delta ^ 2 ≤ s) (ht : t ∈ Set.uIcc s (epsilon ^ 2)) :
    -KerRealRadialSolve1027.radialA
      (fun x =>
        (epsilon ^ 3)⁻¹ * b (x / epsilon ^ 2) / c -
          (delta ^ 3)⁻¹ * b (x / delta ^ 2) / c) t =
      (∫ v in (0 : ℝ)..1, Real.sqrt v * b v) / (4 * c * t * Real.sqrt t) -
        KerRealRadialSolve1027.radialA
          (fun x => (epsilon ^ 3)⁻¹ * b (x / epsilon ^ 2) / c) t := by
  let h : ℝ → ℝ → ℝ := fun a x => (a ^ 3)⁻¹ * b (x / a ^ 2) / c
  let J : ℝ := (∫ v in (0 : ℝ)..1, Real.sqrt v * b v)
  have hcont_eps : Continuous (h epsilon) :=
    KerRealScaledRadialCumulative1062.continuous_scaled_profile b hb c epsilon
  have hcont_del : Continuous (h delta) :=
    KerRealScaledRadialCumulative1062.continuous_scaled_profile b hb c delta
  have hsub :
      KerRealRadialSolve1027.radialA (h epsilon) t -
        KerRealRadialSolve1027.radialA (h delta) t =
      KerRealRadialSolve1027.radialA (fun x => h epsilon x - h delta x) t :=
    KerRealNamedPotentialIdentity1063.radialA_sub (h epsilon) (h delta) hcont_eps hcont_del t
  obtain ⟨hdt, ht_pos⟩ := sq_le_and_pos_of_mem_uIcc delta epsilon s t hdelta hde hds ht
  have hsat : KerRealRadialSolve1027.radialA (h delta) t = J / (4 * c * t * Real.sqrt t) :=
    radialA_eq_limit_of_sq_le b hb hnonneg hzero hright c delta t hc hdelta ht_pos hdt
  linarith

theorem radial_potential_eq_limit_of_sq_le
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t)
    (hzero : 0 < b 0) (hright : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta s : ℝ) (hc : 0 < c) (hepsilon : 0 < epsilon)
    (hdelta : 0 < delta) (hde : delta ≤ epsilon) (hs : 0 < s)
    (hds : delta ^ 2 ≤ s) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t)
      (epsilon ^ 2) s =
      ∫ t in s..(epsilon ^ 2),
        J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t := by
  dsimp only
  have _hepsilon : 0 < epsilon := hepsilon
  have _hs : 0 < s := hs
  rw [KerRealRadialSolve1027.radialP,
    intervalIntegral.integral_symm s (epsilon ^ 2),
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  exact neg_radialA_sub_eq_limit_on_uIcc b hb hnonneg hzero hright c epsilon delta s t
    hc hdelta hde hds ht
end KerRealRadialPotentialAgreement1068
