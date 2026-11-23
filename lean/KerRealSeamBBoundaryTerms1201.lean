import KerRealSeamAHardyFromEnergy1191
import Spatial754
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# J10 seam (b) U1e leaf 8b (1201): boundary terms vanish along a sequence of heights

For a field `f` with finite Hardy integral (`Hardy1172`, accepted SA1 1191, restated there verbatim from the
contract) and a smooth compactly supported real test `φ` on `ℝ²`, there are heights `ε n → 0⁺` along which
`∫ co 2 0 f (q, ε n) φ q → 0` and `∫ co 2 1 f (q, ε n) φ q → 0` (1174 PROOF Step 4, second paragraph).

Route (same mechanism as the card; no added premise):
* `hardySlices_lt_top1201`: Tonelli through the accepted measure-preserving split
  `KerRealStep5A5Completion754.spatial_measurePreserving` / `spatialEquiv_symm`:
  `∫⁻ s in Ioi 0, G s < ⊤`, `G s = ∫⁻ q, ofReal (Σ_{k<6} (co 2 k f (q,s))² / s²)`.
* `exists_smallSlice1201`: pigeonhole against a constant: some `s ∈ (0, δ]` has `G s ≤ ofReal (C/δ)`.
* `amgm_pointwise1201`, `sliceBound1201`: weighted AM-GM `|a b| ≤ (s²/u)(Σ/s²) + u b²` in place of
  Cauchy-Schwarz; no compact set `K` and no integrability of the slices is needed (Bochner integral is totalized,
  `norm_integral_le_lintegral_norm` has no hypothesis).
* the smoothness hypothesis `hf` of the target is not used.
-/

set_option autoImplicit false

namespace KerRealSeamBBoundaryTerms1201

open MeasureTheory Set Filter
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation
open KerRealSeamAHardyFromEnergy1191
open scoped ENNReal Topology

/-- Card 1201 target statement (TARGET.md, character-identical body). -/
def U1eB_stmt : Prop :=
  ∀ f : Field, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH → Hardy1172 f →
    ∀ φ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n => ∫ q, co 2 0 f (![q 0, q 1, ε n] : SpatialPoint) * φ q) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n => ∫ q, co 2 1 f (![q 0, q 1, ε n] : SpatialPoint) * φ q) Filter.atTop (nhds 0)

/-- Tonelli: the Hardy integral, sliced by height through the accepted 754 split, is finite. -/
theorem hardySlices_lt_top1201 (f : Field) (hH : Hardy1172 f) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ q : Fin 2 → ℝ,
      ENNReal.ofReal ((∑ k ∈ Finset.range 6, (co 2 k f (![q 0, q 1, s] : SpatialPoint)) ^ 2) / s ^ 2) < ⊤ := by
  have hI : Integrable (fun z : SpatialPoint => (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2)
      spatialMeasure := hH
  have hmp := KerRealStep5A5Completion754.spatial_measurePreserving
  have heq := hmp.lintegral_comp_emb KerRealStep5A5Completion754.spatialEquiv.symm.measurableEmbedding
    (fun z : SpatialPoint => ENNReal.ofReal ((∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2))
  have hmeas : AEMeasurable (fun p : (Fin 2 → ℝ) × ℝ => ENNReal.ofReal
      ((∑ k ∈ Finset.range 6, (co 2 k f (KerRealStep5A5Completion754.spatialEquiv.symm p)) ^ 2) /
        ((KerRealStep5A5Completion754.spatialEquiv.symm p) 2) ^ 2))
      ((volume : Measure (Fin 2 → ℝ)).prod KerRealStep5A5Completion754.rayMeasure) :=
    (hI.aestronglyMeasurable.comp_measurePreserving hmp).aemeasurable.ennreal_ofReal
  have key : ∫⁻ z, ENNReal.ofReal ((∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2) ∂spatialMeasure =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ q : Fin 2 → ℝ,
        ENNReal.ofReal ((∑ k ∈ Finset.range 6, (co 2 k f (![q 0, q 1, s] : SpatialPoint)) ^ 2) / s ^ 2) := by
    rw [← heq, lintegral_prod_symm _ hmeas]
    simp only [KerRealStep5A5Completion754.spatialEquiv_symm] <;> rfl
  rw [← key]
  exact hI.lintegral_lt_top

/-- Pigeonhole against a constant: a finite lintegral on `(0,∞)` has a value `≤ C/δ` somewhere on `(0,δ]`. -/
theorem exists_smallSlice1201 (G : ℝ → ℝ≥0∞) (hG : ∫⁻ s in Ioi (0 : ℝ), G s < ⊤) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s ∈ Ioc (0 : ℝ) δ, G s ≤ ENNReal.ofReal (((∫⁻ s in Ioi (0 : ℝ), G s).toReal + 1) / δ) := by
  by_contra hcon
  push_neg at hcon
  have hT0 : 0 ≤ (∫⁻ s in Ioi (0 : ℝ), G s).toReal := ENNReal.toReal_nonneg
  have h1 : ∫⁻ _s in Ioc (0 : ℝ) δ, ENNReal.ofReal (((∫⁻ s in Ioi (0 : ℝ), G s).toReal + 1) / δ) ≤
      ∫⁻ s in Ioc (0 : ℝ) δ, G s :=
    lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => (hcon s hs).le)
  have h2 : ∫⁻ s in Ioc (0 : ℝ) δ, G s ≤ ∫⁻ s in Ioi (0 : ℝ), G s := lintegral_mono_set Ioc_subset_Ioi_self
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul (div_nonneg (by linarith) hδ.le)] at h1
  have h3 : ((∫⁻ s in Ioi (0 : ℝ), G s).toReal + 1) / δ * δ = (∫⁻ s in Ioi (0 : ℝ), G s).toReal + 1 := by
    field_simp
  rw [h3] at h1
  have h4 : ∫⁻ s in Ioi (0 : ℝ), G s < ENNReal.ofReal ((∫⁻ s in Ioi (0 : ℝ), G s).toReal + 1) := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt hG.ne]
    linarith
  exact absurd (h1.trans h2) (not_le.mpr h4)

/-- Weighted AM-GM, the pointwise replacement of Cauchy-Schwarz. -/
theorem amgm_pointwise1201 (a b S s u : ℝ) (hs : 0 < s) (hu : 0 < u) (haS : a ^ 2 ≤ S) :
    |a * b| ≤ s ^ 2 / u * (S / s ^ 2) + u * b ^ 2 := by
  have h1 : s ^ 2 / u * (S / s ^ 2) = S / u := by
    field_simp <;> ring
  rw [h1, abs_mul]
  rw [div_add' _ _ _ hu.ne', le_div_iff₀ hu, ← sq_abs b]
  rw [← sq_abs a] at haS
  nlinarith [sq_nonneg (|a| - u * |b|), abs_nonneg a, abs_nonneg b,
    mul_nonneg (mul_nonneg (abs_nonneg a) (abs_nonneg b)) hu.le]

/-- Integrated slice bound at one height. -/
theorem sliceBound1201 (f : Field) (φ : (Fin 2 → ℝ) → ℝ) (hφc : Continuous φ) (k : ℕ) (hk : k < 6)
    (s u : ℝ) (hs : 0 < s) (hu : 0 < u) :
    ∫⁻ q, ENNReal.ofReal ‖co 2 k f (![q 0, q 1, s] : SpatialPoint) * φ q‖ ≤
      ENNReal.ofReal (s ^ 2 / u) * (∫⁻ q : Fin 2 → ℝ,
        ENNReal.ofReal ((∑ j ∈ Finset.range 6, (co 2 j f (![q 0, q 1, s] : SpatialPoint)) ^ 2) / s ^ 2)) +
      ENNReal.ofReal u * (∫⁻ q, ENNReal.ofReal (φ q ^ 2)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right' _
      (((hφc.pow 2).measurable.ennreal_ofReal).const_mul (ENNReal.ofReal u)).aemeasurable]
  refine lintegral_mono fun q => ?_
  have hsum : (co 2 k f (![q 0, q 1, s] : SpatialPoint)) ^ 2 ≤
      ∑ j ∈ Finset.range 6, (co 2 j f (![q 0, q 1, s] : SpatialPoint)) ^ 2 :=
    Finset.single_le_sum (f := fun j => (co 2 j f (![q 0, q 1, s] : SpatialPoint)) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_range.mpr hk)
  have hS0 : 0 ≤ (∑ j ∈ Finset.range 6, (co 2 j f (![q 0, q 1, s] : SpatialPoint)) ^ 2) / s ^ 2 :=
    div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (by positivity)
  have hreal := amgm_pointwise1201 (co 2 k f (![q 0, q 1, s] : SpatialPoint)) (φ q)
    (∑ j ∈ Finset.range 6, (co 2 j f (![q 0, q 1, s] : SpatialPoint)) ^ 2) s u hs hu hsum
  rw [← Real.norm_eq_abs] at hreal
  calc ENNReal.ofReal ‖co 2 k f (![q 0, q 1, s] : SpatialPoint) * φ q‖
      ≤ ENNReal.ofReal (s ^ 2 / u *
          ((∑ j ∈ Finset.range 6, (co 2 j f (![q 0, q 1, s] : SpatialPoint)) ^ 2) / s ^ 2) + u * φ q ^ 2) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg (by positivity) hS0) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hu.le]

/-- The square of a continuous compactly supported test has finite lintegral. -/
theorem phiSq_lt_top1201 (φ : (Fin 2 → ℝ) → ℝ) (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    ∫⁻ q, ENNReal.ofReal (φ q ^ 2) < ⊤ := by
  have hsupp : HasCompactSupport (fun q => φ q ^ 2) :=
    hφs.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
  exact ((hφc.pow 2).integrable_of_hasCompactSupport hsupp).lintegral_lt_top

/-- The boundary-term estimate at a selected height. -/
theorem sliceEstimate1201 (f : Field) (φ : (Fin 2 → ℝ) → ℝ) (hφc : Continuous φ) (k : ℕ) (hk : k < 6)
    (u s C P : ℝ) (hu : 0 < u) (hs : 0 < s) (hsu : s ≤ u ^ 2) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hGs : ∫⁻ q : Fin 2 → ℝ,
        ENNReal.ofReal ((∑ j ∈ Finset.range 6, (co 2 j f (![q 0, q 1, s] : SpatialPoint)) ^ 2) / s ^ 2) ≤
      ENNReal.ofReal (C / u ^ 2))
    (hΦ : ∫⁻ q, ENNReal.ofReal (φ q ^ 2) = ENNReal.ofReal P) :
    ‖∫ q, co 2 k f (![q 0, q 1, s] : SpatialPoint) * φ q‖ ≤ (C + P) * u := by
  have h1 := norm_integral_le_lintegral_norm (μ := (volume : Measure (Fin 2 → ℝ)))
    (fun q => co 2 k f (![q 0, q 1, s] : SpatialPoint) * φ q)
  have h2 := sliceBound1201 f φ hφc k hk s u hs hu
  rw [hΦ] at h2
  have hss : s * s ≤ u ^ 2 * u ^ 2 := mul_le_mul hsu hsu hs.le (sq_nonneg u)
  have hreal : s ^ 2 / u * (C / u ^ 2) ≤ C * u := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hss hC]
  have h3 : ENNReal.ofReal (s ^ 2 / u) * ∫⁻ q : Fin 2 → ℝ,
        ENNReal.ofReal ((∑ j ∈ Finset.range 6, (co 2 j f (![q 0, q 1, s] : SpatialPoint)) ^ 2) / s ^ 2) ≤
      ENNReal.ofReal (C * u) :=
    calc _ ≤ ENNReal.ofReal (s ^ 2 / u) * ENNReal.ofReal (C / u ^ 2) := mul_le_mul_left' hGs _
      _ = ENNReal.ofReal (s ^ 2 / u * (C / u ^ 2)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (C * u) := ENNReal.ofReal_le_ofReal hreal
  have h4 : ∫⁻ q, ENNReal.ofReal ‖co 2 k f (![q 0, q 1, s] : SpatialPoint) * φ q‖ ≤
      ENNReal.ofReal ((C + P) * u) := by
    calc _ ≤ _ := h2
      _ ≤ ENNReal.ofReal (C * u) + ENNReal.ofReal u * ENNReal.ofReal P := add_le_add_right h3 _
      _ = ENNReal.ofReal ((C + P) * u) := by
        rw [← ENNReal.ofReal_mul hu.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  calc ‖∫ q, co 2 k f (![q 0, q 1, s] : SpatialPoint) * φ q‖ ≤ _ := h1
    _ ≤ (ENNReal.ofReal ((C + P) * u)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h4
    _ = (C + P) * u := ENNReal.toReal_ofReal (by positivity)

/-- Card 1201 (seam (b) U1e leaf 8b). -/
theorem seamB_boundaryTermsVanish1201 : U1eB_stmt := by
  intro f _hf hH φ hφ hφs
  have hφc : Continuous φ := hφ.continuous
  have hG := hardySlices_lt_top1201 f hH
  have hsel := fun n : ℕ => exists_smallSlice1201 (fun s => ∫⁻ q : Fin 2 → ℝ,
      ENNReal.ofReal ((∑ k ∈ Finset.range 6, (co 2 k f (![q 0, q 1, s] : SpatialPoint)) ^ 2) / s ^ 2)) hG
      ((1 / ((n : ℝ) + 1)) ^ 2) (by positivity)
  choose ε hεmem hεG using hsel
  have hΦt := phiSq_lt_top1201 φ hφc hφs
  have hΦ : ∫⁻ q, ENNReal.ofReal (φ q ^ 2) = ENNReal.ofReal (∫⁻ q, ENNReal.ofReal (φ q ^ 2)).toReal :=
    (ENNReal.ofReal_toReal hΦt.ne).symm
  have hC : 0 ≤ (∫⁻ s in Ioi (0 : ℝ), ∫⁻ q : Fin 2 → ℝ,
      ENNReal.ofReal ((∑ k ∈ Finset.range 6, (co 2 k f (![q 0, q 1, s] : SpatialPoint)) ^ 2) / s ^ 2)).toReal
        + 1 := add_nonneg ENNReal.toReal_nonneg zero_le_one
  have hu : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hsq : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) ^ 2 ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have h0 : 0 ≤ 1 / ((n : ℝ) + 1) := (hu n).le
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hbound : ∀ k : ℕ, k < 6 → ∀ n : ℕ,
      ‖∫ q, co 2 k f (![q 0, q 1, ε n] : SpatialPoint) * φ q‖ ≤
        (((∫⁻ s in Ioi (0 : ℝ), ∫⁻ q : Fin 2 → ℝ,
          ENNReal.ofReal ((∑ k ∈ Finset.range 6, (co 2 k f (![q 0, q 1, s] : SpatialPoint)) ^ 2) / s ^ 2)).toReal
            + 1) + (∫⁻ q, ENNReal.ofReal (φ q ^ 2)).toReal) * (1 / ((n : ℝ) + 1)) :=
    fun k hk n => sliceEstimate1201 f φ hφc k hk (1 / ((n : ℝ) + 1)) (ε n) _ _ (hu n) (hεmem n).1
      (hεmem n).2 hC ENNReal.toReal_nonneg (hεG n) hΦ
  have hlim : ∀ c : ℝ, Tendsto (fun n : ℕ => c * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := fun c => by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c
    rwa [mul_zero] at this
  refine ⟨ε, fun n => (hεmem n).1, ?_, ?_, ?_⟩
  · exact squeeze_zero (fun n => (hεmem n).1.le) (fun n => (hεmem n).2.trans (hsq n))
      tendsto_one_div_add_atTop_nhds_zero_nat
  · exact squeeze_zero_norm (hbound 0 (by norm_num)) (hlim _)
  · exact squeeze_zero_norm (hbound 1 (by norm_num)) (hlim _)

end KerRealSeamBBoundaryTerms1201
