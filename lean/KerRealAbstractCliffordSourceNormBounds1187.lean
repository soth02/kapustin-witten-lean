import KerRealAbstractCliffordCutoffSource1184
import KerRealLocalizedSourceNorm949
/-! # R1 leaf L7: the Lp bound of the abstract Clifford cutoff source (job kerreal-r1sourcenorm7-1187-370678)

Transcription of the accepted 949 proof of `KerRealLocalizedSourceNorm949.source_norm_bounds`
(work/parallel-kw/kerreal-c1norm-949-9d17bb/src/KerRealLocalizedSourceNorm949.lean:31-75) from the 935 source at
`E = En 4` to `sourceA α` at every `n`, `m` and every `α` with the LEFT Clifford relation:
* 935 `supplied_cutoff_source` ↦ accepted L6 `suppliedCutoffSourceA1184` (same binders);
* 949 `source_pow_le_indicator` (typed at the 935 source) ↦ restated below at `sourceA α` (same proof text);
* 949 `ball_measurable`, `root_scale` are carrier-free and reused unchanged.
This module does not import the sorry-bearing 1175 skeleton. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff Topology BigOperators

namespace KerRealAbstractCliffordSourceNormBounds1187

open KerRealAbstractCliffordCutoffSource1184 (Z En)
open KerRealAbstractCliffordAlgebra1178 (CliffordRel)
open KerRealAbstractCliffordDerivative1178 (principalA sourceA)

/-- 949 `source_pow_le_indicator` at `sourceA α`: pointwise majorant of the source by the zero extension of
`‖F‖^p` off `ball R`. -/
theorem sourceA_pow_le_indicator1187 {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m))
    (R : ℝ) (chi : Z → ℝ) (F : Z → En n) (c : ℝ) (p : ℕ) (hp : p ≠ 0)
    (hin : ∀ z ∈ KerRealSuppliedCutoffSource935.ball R, ‖sourceA α chi F z‖ ≤ c * ‖F z‖)
    (hout : ∀ z : Z, z ∉ KerRealSuppliedCutoffSource935.ball R → sourceA α chi F z = 0) (z : Z) :
    ‖sourceA α chi F z‖ ^ p ≤
      c ^ p * (KerRealSuppliedCutoffSource935.ball R).indicator (fun q => ‖F q‖ ^ p) z := by
  by_cases hz : z ∈ KerRealSuppliedCutoffSource935.ball R
  · rw [Set.indicator_of_mem hz, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hin z hz) p
  · rw [Set.indicator_of_not_mem hz, hout z hz, norm_zero, zero_pow hp, mul_zero]

/-- R1 leaf L7 (1175 skeleton `source_norm_bounds`, KerRealR1AbstractClifford1175.lean:175-196, same binders and
conclusion; the skeleton's section variable `α` is explicit). -/
theorem sourceA_norm_bounds1187 {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m)) (hα : CliffordRel α)
    (R : ℝ) (hR : R = 1 ∨ R = (3/4 : ℝ)) (chi : Z → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hchi : ContDiff ℝ ∞ chi) (hcompact : HasCompactSupport chi) (hrange : ∀ z : Z, 0 ≤ chi z ∧ chi z ≤ 1)
    (hsupport : tsupport chi ⊆ KerRealSuppliedCutoffSource935.ball R)
    (hgradient : ∀ z : Z, Real.sqrt (∑ j : Fin 3, (KerRealE1SymbolBridge924.coordDeriv chi z j)^2) ≤ M)
    (F : Z → En n) (V : Z → (En n →L[ℝ] En m)) (K : ℝ) (hK : 0 ≤ K)
    (hF : ContDiffOn ℝ ∞ F (KerRealSuppliedCutoffSource935.ball 1))
    (hV : AEStronglyMeasurable V (volume.restrict (KerRealSuppliedCutoffSource935.ball 1)))
    (hF2 : IntegrableOn (fun z => ‖F z‖^2) (KerRealSuppliedCutoffSource935.ball 1) volume)
    (hsystem : ∀ z ∈ KerRealSuppliedCutoffSource935.ball 1, ‖V z‖ ≤ K ∧ principalA α F z + (V z) (F z) = 0)
    (p : ℕ) (hp : p = 2 ∨ p = 4)
    (hFp : IntegrableOn (fun z => ‖F z‖^p) (KerRealSuppliedCutoffSource935.ball R) volume) :
    Integrable (fun z => ‖sourceA α chi F z‖^p) volume ∧
    (∫ z : Z, ‖sourceA α chi F z‖^p ∂volume) ^ ((1 : ℝ) / (p : ℝ)) ≤
      (M + K) * (∫ z in KerRealSuppliedCutoffSource935.ball R, ‖F z‖^p ∂volume) ^ ((1 : ℝ) / (p : ℝ)) := by
  obtain ⟨-, -, hsmooth, -, hin, hout⟩ :=
    KerRealAbstractCliffordCutoffSource1184.suppliedCutoffSourceA1184 α hα R hR chi M hM hchi hcompact hrange
      hsupport hgradient F V K hK hF hV hF2 hsystem
  have hp0 : p ≠ 0 := by rcases hp with h | h <;> omega
  have hMK : 0 ≤ M + K := add_nonneg hM hK
  have hui : Integrable ((KerRealSuppliedCutoffSource935.ball R).indicator (fun q => ‖F q‖ ^ p)) volume :=
    hFp.integrable_indicator (KerRealLocalizedSourceNorm949.ball_measurable R)
  have hmeas : AEStronglyMeasurable (fun z => ‖sourceA α chi F z‖ ^ p) volume :=
    (hsmooth.continuous.norm.pow p).aestronglyMeasurable
  have hdom : ∀ z : Z, ‖sourceA α chi F z‖ ^ p ≤
      (M + K) ^ p * (KerRealSuppliedCutoffSource935.ball R).indicator (fun q => ‖F q‖ ^ p) z :=
    sourceA_pow_le_indicator1187 α R chi F (M + K) p hp0 (fun z hz => (hin z hz).2) hout
  have hint : Integrable (fun z => ‖sourceA α chi F z‖ ^ p) volume := by
    refine (hui.const_mul ((M + K) ^ p)).mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) p)]
    exact hdom z
  refine ⟨hint, ?_⟩
  have hI : 0 ≤ ∫ z in KerRealSuppliedCutoffSource935.ball R, ‖F z‖ ^ p ∂volume :=
    setIntegral_nonneg (KerRealLocalizedSourceNorm949.ball_measurable R) fun z _ => pow_nonneg (norm_nonneg _) p
  have hle : (∫ z : Z, ‖sourceA α chi F z‖ ^ p ∂volume) ≤
      (M + K) ^ p * ∫ z in KerRealSuppliedCutoffSource935.ball R, ‖F z‖ ^ p ∂volume := by
    calc (∫ z : Z, ‖sourceA α chi F z‖ ^ p ∂volume)
        ≤ ∫ z : Z, (M + K) ^ p *
            (KerRealSuppliedCutoffSource935.ball R).indicator (fun q => ‖F q‖ ^ p) z ∂volume :=
          integral_mono hint (hui.const_mul _) hdom
      _ = (M + K) ^ p *
            ∫ z : Z, (KerRealSuppliedCutoffSource935.ball R).indicator (fun q => ‖F q‖ ^ p) z ∂volume :=
          integral_const_mul _ _
      _ = (M + K) ^ p * ∫ z in KerRealSuppliedCutoffSource935.ball R, ‖F z‖ ^ p ∂volume := by
          rw [integral_indicator (KerRealLocalizedSourceNorm949.ball_measurable R)]
  calc (∫ z : Z, ‖sourceA α chi F z‖ ^ p ∂volume) ^ ((1 : ℝ) / (p : ℝ))
      ≤ ((M + K) ^ p * ∫ z in KerRealSuppliedCutoffSource935.ball R, ‖F z‖ ^ p ∂volume) ^
          ((1 : ℝ) / (p : ℝ)) :=
        Real.rpow_le_rpow (integral_nonneg fun z => pow_nonneg (norm_nonneg _) p) hle
          (by positivity)
    _ = (M + K) * (∫ z in KerRealSuppliedCutoffSource935.ball R, ‖F z‖ ^ p ∂volume) ^ ((1 : ℝ) / (p : ℝ)) :=
        KerRealLocalizedSourceNorm949.root_scale p hp0 (M + K) _ hMK hI

end KerRealAbstractCliffordSourceNormBounds1187
