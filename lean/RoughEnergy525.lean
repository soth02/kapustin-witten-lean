import Contract525
import Translation525
import Convergence1522
import Input2ForwardLebesgue525
import FiniteDifference525
import Input2L2Pairing525

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace Input2RoughEnergy525

theorem shifted_memLp {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (a c h0 h : ℝ) (hh : 0 ≤ h) (hh0 : h ≤ h0)
    (u : ℝ → K) (hu : MemLp u 2 (volume.restrict (Ioo a (c+h0)))) :
    MemLp (fun R => u (R+h)) 2 (volume.restrict (Ioo a c)) := by
  let f := (Ioo a (c+h0)).indicator u
  have hf : MemLp f 2 volume := (memLp_indicator_iff_restrict measurableSet_Ioo).2 hu
  have hs := (hf.comp_measurePreserving (measurePreserving_add_right volume h)).mono_measure
    (Measure.restrict_le_self (s := Ioo a c))
  apply hs.ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with R hR
  exact (Input2SteklovTranslation525.indicator_agreement a c h0 h R hh hh0 hR u).1

theorem pairing_limit {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (a c h0 : ℝ) (hac : a < c) (hh0 : 0 < h0) (u g : ℝ → K)
    (hu : MemLp u 2 (volume.restrict (Ioo a (c+h0))))
    (hg : MemLp g 2 (volume.restrict (Ioo a (c+h0)))) :
    Tendsto (fun h : ℝ => ∫ R in a..c,
      (⟪u (R+h) + u R, h⁻¹ • (∫ r in R..R+h, g r)⟫_ℂ).re)
      (𝓝[>] 0) (𝓝 (∫ R in a..c, 2 * (⟪u R, g R⟫_ℂ).re)) := by
  have hm : volume.restrict (Ioo a c) ≤ volume.restrict (Ioo a (c+h0)) :=
    Measure.restrict_mono_set _ (by intro R hR; exact ⟨hR.1, by linarith [hR.2]⟩)
  have hu' := hu.mono_measure hm
  have hg' := hg.mono_measure hm
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ h0 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hh0).filter_mono nhdsWithin_le_nhds] with h hp hs
    exact ⟨hp, hs.le⟩
  have hF : ∀ᶠ h : ℝ in 𝓝[>] 0,
      MemLp (fun R => u (R+h) + u R) 2 (volume.restrict (Ioo a c)) := by
    filter_upwards [he] with h hh
    exact (shifted_memLp a c h0 h hh.1.le hh.2 u hu).add hu'
  have hG : ∀ᶠ h : ℝ in 𝓝[>] 0,
      MemLp (fun R => h⁻¹ • ∫ r in R..R+h, g r) 2 (volume.restrict (Ioo a c)) := by
    filter_upwards [he] with h hh
    exact (Input2SteklovContraction525.steklov_memLp_and_contraction
      a c h0 h hac hh.1 hh.2 g hg).1
  have hconv := Input2SteklovTranslation525.translation_tendsto a c h0 hac hh0 u hu
  have hconv' : Tendsto (fun h : ℝ => eLpNorm
      (fun R => (u (R+h) + u R) - (u R + u R)) 2
      (volume.restrict (Ioo a c))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_sub_add_right_eq_sub] using hconv
  have H := Input2L2Pairing525.pairing_tendsto a c hac
    (fun h R => u (R+h) + u R) (fun h R => h⁻¹ • ∫ r in R..R+h, g r)
    (fun R => u R + u R) g hF hG (hu'.add hu') hg' hconv'
    (Input2SteklovConvergence1522.steklov_tendsto a c h0 hac hh0 g hg)
  simpa only [inner_add_left, Complex.add_re, two_mul] using H

theorem rough_energy_identity {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (hS : ∀ v w : K, ⟪S v, w⟫_ℂ = ⟪v, S w⟫_ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (u g x : ℝ → K)
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 ρ)))
    (hg : ∀ a c : ℝ, 0 < a → a < c → c < ρ →
      MemLp g 2 (volume.restrict (Set.Ioo a c)))
    (hx : ContinuousOn x (Set.Ioo 0 ρ))
    (hxS : ∀ᵐ R ∂(volume.restrict (Set.Ioo 0 ρ)), x R = S (u R))
    (hprim : ∀ s t : ℝ, 0 < s → s < t → t < ρ → x t - x s = ∫ r in s..t, g r) :
    ∃ G : Set ℝ, G ⊆ Set.Ioo 0 ρ ∧ volume (Set.Ioo 0 ρ \ G) = 0 ∧
      ∀ a ∈ G, ∀ c ∈ G, a < c →
        (⟪u c, x c⟫_ℂ).re - (⟪u a, x a⟫_ℂ).re =
          ∫ R in a..c, 2 * (⟪u R, g R⟫_ℂ).re := by
  let q : ℝ → ℝ := fun R => (⟪u R, x R⟫_ℂ).re
  have hxl : MemLp x 2 (volume.restrict (Ioo 0 ρ)) :=
    (S.comp_memLp' hu).ae_eq (by filter_upwards [hxS] with R hR using hR.symm)
  have hqi := Input2RoughFiniteDifference525.pairing_integrable hu hxl
  have hgood := Input2ForwardLebesgue525.forward_average_tendsto 0 ρ q hqi
  let G := {t : ℝ | t ∈ Ioo 0 ρ ∧ Tendsto
    (fun h : ℝ => h⁻¹ * ∫ s in t..t+h, q s) (𝓝[>] 0) (𝓝 (q t))}
  refine ⟨G, fun t ht => ht.1, ?_, ?_⟩
  · apply measure_mono_null _ (ae_iff.mp hgood)
    intro t ht
    exact fun hh => ht.2 ⟨ht.1, hh ht.1⟩
  · intro a ha c hc hac
    let h0 := (ρ-c)/2
    have hh0 : 0 < h0 := by dsimp [h0]; linarith [hc.1.2]
    have hch : c+h0 < ρ := by dsimp [h0]; linarith [hc.1.2]
    have hu' : MemLp u 2 (volume.restrict (Ioo a (c+h0))) :=
      hu.mono_measure (Measure.restrict_mono_set _ (by
        intro R hR; exact ⟨lt_trans ha.1.1 hR.1, lt_trans hR.2 hch⟩))
    have hg' := hg a (c+h0) ha.1.1 (by linarith) hch
    have HL := pairing_limit a c h0 hac hh0 u g hu' hg'
    have HR := hc.2.sub ha.2
    have he : (fun h : ℝ => ∫ R in a..c,
        (⟪u (R+h) + u R, h⁻¹ • (∫ r in R..R+h, g r)⟫_ℂ).re) =ᶠ[𝓝[>] 0]
        (fun h : ℝ => h⁻¹ * (∫ R in c..c+h, q R) -
          h⁻¹ * (∫ R in a..a+h, q R)) := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds hh0).filter_mono nhdsWithin_le_nhds] with h hp hs
      rw [Input2RoughFiniteDifference525.integrated_finite_difference
        S hS ρ u g x hu hg hx hxS hprim a c h ha.1.1 hac hp (by linarith)]
      exact mul_sub _ _ _
    exact tendsto_nhds_unique HR (HL.congr' he)

end Input2RoughEnergy525
