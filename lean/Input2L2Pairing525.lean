import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace Input2L2Pairing525

/-- API/type probe: the L2 inner product is the integral of the pointwise inner product. -/
example {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {μ : Measure ℝ}
    (u v : Lp K 2 μ) : ⟪u, v⟫_ℂ = ∫ R, ⟪u R, v R⟫_ℂ ∂μ := L2.inner_def u v

/-- Real part of the integrated pointwise pairing equals the real part of the L2 pairing of
the `toLp` representatives. -/
theorem integral_re_inner_eq_L2 {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {μ : Measure ℝ} (F G : ℝ → K) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    ∫ R, (⟪F R, G R⟫_ℂ).re ∂μ = (⟪hF.toLp F, hG.toLp G⟫_ℂ).re := by
  have h1 : (fun R => ⟪(hF.toLp F) R, (hG.toLp G) R⟫_ℂ) =ᵐ[μ] fun R => ⟪F R, G R⟫_ℂ := by
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with R e1 e2
    rw [e1, e2]
  have hint : Integrable (fun R => ⟪F R, G R⟫_ℂ) μ :=
    (L2.integrable_inner (𝕜 := ℂ) (hF.toLp F) (hG.toLp G)).congr h1
  rw [L2.inner_def, integral_congr_ae h1]
  exact integral_re hint

open Classical in
/-- A family that is eventually in L2 and converges to `φ` in the L2 seminorm converges in
`Lp K 2 μ` after taking `toLp` (with the junk value `0` off the eventual set). -/
theorem toLp_tendsto {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {μ : Measure ℝ} {l : Filter ℝ} (Φ : ℝ → ℝ → K) (φ : ℝ → K)
    (hΦ : ∀ᶠ h in l, MemLp (Φ h) 2 μ) (hφ : MemLp φ 2 μ)
    (hconv : Tendsto (fun h => eLpNorm (fun R => Φ h R - φ R) 2 μ) l (𝓝 0)) :
    Tendsto (fun h => if hh : MemLp (Φ h) 2 μ then hh.toLp (Φ h) else (0 : Lp K 2 μ)) l
      (𝓝 (hφ.toLp φ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun h => (eLpNorm (fun R => Φ h R - φ R) 2 μ).toReal) l (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
    simpa using this
  refine h0.congr' ?_
  filter_upwards [hΦ] with h hh
  rw [dif_pos hh, ← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

theorem pairing_tendsto {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (a c : ℝ) (hac : a < c) (Fh Gh : ℝ → ℝ → K) (f k : ℝ → K)
    (hF : ∀ᶠ h in 𝓝[>] (0 : ℝ), MemLp (Fh h) 2 (volume.restrict (Set.Ioo a c)))
    (hG : ∀ᶠ h in 𝓝[>] (0 : ℝ), MemLp (Gh h) 2 (volume.restrict (Set.Ioo a c)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo a c)))
    (hk : MemLp k 2 (volume.restrict (Set.Ioo a c)))
    (hFf : Tendsto (fun h : ℝ => eLpNorm (fun R : ℝ => Fh h R - f R) 2
      (volume.restrict (Set.Ioo a c))) (𝓝[>] 0) (𝓝 0))
    (hGk : Tendsto (fun h : ℝ => eLpNorm (fun R : ℝ => Gh h R - k R) 2
      (volume.restrict (Set.Ioo a c))) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ => ∫ R in a..c, (⟪Fh h R, Gh h R⟫_ℂ).re) (𝓝[>] 0)
      (𝓝 (∫ R in a..c, (⟪f R, k R⟫_ℂ).re)) := by
  have hconv : ∀ g : ℝ → ℝ, ∫ R in a..c, g R = ∫ R in Set.Ioo a c, g R := fun g => by
    rw [intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo]
  have hFL := toLp_tendsto Fh f hF hf hFf
  have hGL := toLp_tendsto Gh k hG hk hGk
  have hlim := (Complex.continuous_re.tendsto _).comp (Filter.Tendsto.inner (𝕜 := ℂ) hFL hGL)
  rw [hconv, integral_re_inner_eq_L2 f k hf hk]
  refine hlim.congr' ?_
  filter_upwards [hF, hG] with h hFh hGh
  rw [hconv, integral_re_inner_eq_L2 (Fh h) (Gh h) hFh hGh]
  simp only [Function.comp_apply, dif_pos hFh, dif_pos hGh]

end Input2L2Pairing525
