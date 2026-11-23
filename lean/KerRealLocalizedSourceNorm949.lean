import KerRealSuppliedCutoffSource935
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff Topology
namespace KerRealLocalizedSourceNorm949
open KerRealSuppliedCutoffSource935

theorem ball_measurable (R : ℝ) : MeasurableSet (ball R) :=
  (ball_open R).measurableSet

/-- The scalar root step `(c^p * I)^(1/p) = c * I^(1/p)` for `c, I ≥ 0`, `p ≠ 0`;
no division by `c` and no positivity of `I`. -/
theorem root_scale (p : ℕ) (hp : p ≠ 0) (c I : ℝ) (hc : 0 ≤ c) (hI : 0 ≤ I) :
    (c ^ p * I) ^ ((1 : ℝ) / (p : ℝ)) = c * I ^ ((1 : ℝ) / (p : ℝ)) := by
  rw [Real.mul_rpow (pow_nonneg hc p) hI, one_div, Real.pow_rpow_inv_natCast hc hp]

/-- Pointwise majorant of the localized source by the zero extension of `‖F‖^p` off `ball R`. -/
theorem source_pow_le_indicator
    (R : ℝ) (chi : Z → ℝ) (F : Z → E) (c : ℝ) (p : ℕ) (hp : p ≠ 0)
    (hin : ∀ z ∈ ball R, ‖source chi F z‖ ≤ c * ‖F z‖)
    (hout : ∀ z : Z, z ∉ ball R → source chi F z = 0) (z : Z) :
    ‖source chi F z‖ ^ p ≤ c ^ p * (ball R).indicator (fun q => ‖F q‖ ^ p) z := by
  by_cases hz : z ∈ ball R
  · rw [Set.indicator_of_mem hz, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hin z hz) p
  · rw [Set.indicator_of_not_mem hz, hout z hz, norm_zero, zero_pow hp, mul_zero]

theorem source_norm_bounds
    (R : ℝ) (hR : R = 1 ∨ R = (3/4 : ℝ))
    (chi : Z → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hchi : ContDiff ℝ ∞ chi) (hcompact : HasCompactSupport chi)
    (hrange : ∀ z : Z, 0 ≤ chi z ∧ chi z ≤ 1)
    (hsupport : tsupport chi ⊆ ball R)
    (hgradient : ∀ z : Z,
      Real.sqrt (∑ j : Fin 3, (KerRealE1SymbolBridge924.coordDeriv chi z j)^2) ≤ M)
    (F : Z → E) (V : Z → (E →L[ℝ] E)) (K : ℝ) (hK : 0 ≤ K)
    (hF : ContDiffOn ℝ ∞ F (ball 1))
    (hV : AEStronglyMeasurable V (volume.restrict (ball 1)))
    (hF2 : IntegrableOn (fun z => ‖F z‖^2) (ball 1) volume)
    (hsystem : ∀ z ∈ ball 1, ‖V z‖ ≤ K ∧
      KerRealE1SymbolBridge924.principal F z + (V z) (F z) = 0)
    (p : ℕ) (hp : p = 2 ∨ p = 4)
    (hFp : IntegrableOn (fun z => ‖F z‖^p) (ball R) volume) :
    Integrable (fun z => ‖source chi F z‖^p) volume ∧
    (∫ z : Z, ‖source chi F z‖^p ∂volume) ^ ((1 : ℝ) / (p : ℝ)) ≤
      (M + K) * (∫ z in ball R, ‖F z‖^p ∂volume) ^ ((1 : ℝ) / (p : ℝ)) := by
  obtain ⟨-, -, hsmooth, -, hin, hout⟩ :=
    supplied_cutoff_source R hR chi M hM hchi hcompact hrange hsupport hgradient
      F V K hK hF hV hF2 hsystem
  have hp0 : p ≠ 0 := by rcases hp with h | h <;> omega
  have hMK : 0 ≤ M + K := add_nonneg hM hK
  have hui : Integrable ((ball R).indicator (fun q => ‖F q‖ ^ p)) volume :=
    hFp.integrable_indicator (ball_measurable R)
  have hmeas : AEStronglyMeasurable (fun z => ‖source chi F z‖ ^ p) volume :=
    (hsmooth.continuous.norm.pow p).aestronglyMeasurable
  have hdom : ∀ z : Z, ‖source chi F z‖ ^ p ≤
      (M + K) ^ p * (ball R).indicator (fun q => ‖F q‖ ^ p) z :=
    source_pow_le_indicator R chi F (M + K) p hp0 (fun z hz => (hin z hz).2) hout
  have hint : Integrable (fun z => ‖source chi F z‖ ^ p) volume := by
    refine (hui.const_mul ((M + K) ^ p)).mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) p)]
    exact hdom z
  refine ⟨hint, ?_⟩
  have hI : 0 ≤ ∫ z in ball R, ‖F z‖ ^ p ∂volume :=
    setIntegral_nonneg (ball_measurable R) fun z _ => pow_nonneg (norm_nonneg _) p
  have hle : (∫ z : Z, ‖source chi F z‖ ^ p ∂volume) ≤
      (M + K) ^ p * ∫ z in ball R, ‖F z‖ ^ p ∂volume := by
    calc (∫ z : Z, ‖source chi F z‖ ^ p ∂volume)
        ≤ ∫ z : Z, (M + K) ^ p * (ball R).indicator (fun q => ‖F q‖ ^ p) z ∂volume :=
          integral_mono hint (hui.const_mul _) hdom
      _ = (M + K) ^ p * ∫ z : Z, (ball R).indicator (fun q => ‖F q‖ ^ p) z ∂volume :=
          integral_const_mul _ _
      _ = (M + K) ^ p * ∫ z in ball R, ‖F z‖ ^ p ∂volume := by
          rw [integral_indicator (ball_measurable R)]
  calc (∫ z : Z, ‖source chi F z‖ ^ p ∂volume) ^ ((1 : ℝ) / (p : ℝ))
      ≤ ((M + K) ^ p * ∫ z in ball R, ‖F z‖ ^ p ∂volume) ^ ((1 : ℝ) / (p : ℝ)) :=
        Real.rpow_le_rpow (integral_nonneg fun z => pow_nonneg (norm_nonneg _) p) hle
          (by positivity)
    _ = (M + K) * (∫ z in ball R, ‖F z‖ ^ p ∂volume) ^ ((1 : ℝ) / (p : ℝ)) :=
        root_scale p hp0 (M + K) _ hMK hI

end KerRealLocalizedSourceNorm949
