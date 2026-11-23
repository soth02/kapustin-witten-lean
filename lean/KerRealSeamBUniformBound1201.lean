import KerRealSeamBSectionPair1189
import KerRealSeamBTruncatedPrimitives1192
import KerRealSeamAFibreFromBound1191
import Mathlib.Analysis.SpecialFunctions.Integrals

/-!
# J10 seam (b) U1e leaf 8a (1201): uniform `K √ε` bound for `primR - truncR`, `primI - truncI`

Port of accepted Written 1174 PROOF Step 4, first paragraph (PROOF.md:77) with (0.3) (PROOF.md:39):
`R(q,y) - R_ε(q,y) = ∫_0^ε D(q,s) ds` and `|D(q,s)| ≤ K0 s^(-1/2)`, so `|R - R_ε| ≤ 2 K0 √ε`, uniformly in `q`
and `y ≥ ε`; likewise for `I`.

* Objects are imported from their accepted restatements (no restatement here): `primR`, `primI`, `Fibre1172ii`
  from U0 `KerRealSeamBSectionPair1189`; `truncR`, `truncI` from U1b `KerRealSeamBTruncatedPrimitives1192`;
  `Bound1172i` from F3 `KerRealSeamAFibreFromBound1191`. Each is a verbatim restatement of the premise-free
  1183 contract definition; the match is checked by `Iff.rfl` / `rfl` in the check unit only. This module does
  NOT import the sorry-bearing 1183 contract.
* Route: component integrability by projecting the `Fibre1172ii` pair with the continuous linear map
  `PiLp.proj 2 _ i`; `intervalIntegral.integral_add_adjacent_intervals` on `[0, ε] ∪ [ε, y]`;
  `intervalIntegral.norm_integral_le_of_norm_le` against `K0 s^(-1/2)`; `integral_rpow`.
-/

set_option autoImplicit false

namespace KerRealSeamBUniformBound1201

open MeasureTheory Set
open KWJoinObjects796 KWA3StaticSlices
open KerRealSeamBSectionPair1189 (primR primI Fibre1172ii)
open KerRealSeamBTruncatedPrimitives1192 (truncR truncI)
open KerRealSeamAFibreFromBound1191 (Bound1172i)

/-- Contract row U1e, leaf 8a (statement of TARGET.md, verbatim). -/
def U1eA_stmt : Prop :=
  ∀ f : Field, Bound1172i f → Fibre1172ii f →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε y : ℝ, 0 < ε → ε ≤ y → ∀ q : Fin 2 → ℝ,
      |primR f y q - truncR f ε y q| ≤ K * Real.sqrt ε ∧
      |primI f y q - truncI f ε y q| ≤ K * Real.sqrt ε

/-- The closed computation `∫_0^ε K0 s^(-1/2) ds = 2 K0 √ε` (Mathlib's real `rpow` and totalized `√`). -/
theorem integral_const_mul_rpow_neg_half1201 (K0 ε : ℝ) :
    ∫ s in (0 : ℝ)..ε, K0 * s ^ (-(1 / 2 : ℝ)) = 2 * K0 * Real.sqrt ε := by
  have he : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)), he,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, ← Real.sqrt_eq_rpow]
  ring

/-- Generic one-variable form of the bound: an interval-integrable `g` on `0..y` with
`|g s| ≤ K0 / √s` for `s > 0` satisfies `|∫_0^y g - ∫_ε^y g| ≤ 2 K0 √ε` for `0 < ε ≤ y`. -/
theorem diff_bound1201 (g : ℝ → ℝ) (K0 ε y : ℝ) (hK0 : 0 ≤ K0) (hε : 0 < ε) (hεy : ε ≤ y)
    (hg : IntervalIntegrable g volume 0 y) (hb : ∀ s : ℝ, 0 < s → |g s| ≤ K0 / Real.sqrt s) :
    |(∫ s in (0 : ℝ)..y, g s) - ∫ s in ε..y, g s| ≤ 2 * K0 * Real.sqrt ε := by
  have hy : 0 ≤ y := hε.le.trans hεy
  have h0ε : IntervalIntegrable g volume 0 ε := hg.mono_set (by
    rw [uIcc_of_le hε.le, uIcc_of_le hy]
    exact Icc_subset_Icc le_rfl hεy)
  have hεy' : IntervalIntegrable g volume ε y := hg.mono_set (by
    rw [uIcc_of_le hεy, uIcc_of_le hy]
    exact Icc_subset_Icc hε.le le_rfl)
  have hdiff : (∫ s in (0 : ℝ)..y, g s) - ∫ s in ε..y, g s = ∫ s in (0 : ℝ)..ε, g s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h0ε hεy']
    ring
  rw [hdiff]
  have hdom : IntervalIntegrable (fun s : ℝ => K0 * s ^ (-(1 / 2 : ℝ))) volume 0 ε :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul K0
  have hae : ∀ᵐ t ∂(volume.restrict (Set.uIoc (0 : ℝ) ε)), ‖g t‖ ≤ K0 * t ^ (-(1 / 2 : ℝ)) := by
    refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall ?_)
    intro t ht
    rw [Set.uIoc_of_le hε.le] at ht
    have ht0 : 0 < t := ht.1
    have hrp : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
      rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
    rw [Real.norm_eq_abs, hrp, ← div_eq_mul_inv]
    exact hb t ht0
  have hle := intervalIntegral.norm_integral_le_of_norm_le hae hdom
  rw [integral_const_mul_rpow_neg_half1201 K0 ε, Real.norm_eq_abs] at hle
  have hnn : 0 ≤ 2 * K0 * Real.sqrt ε := by positivity
  rwa [abs_of_nonneg hnn] at hle

/-- Component integrability: coordinate `i` of an interval-integrable `EuclideanSpace ℝ (Fin 2)`-valued map. -/
theorem intervalIntegrable_coord1201 {F : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hF : IntervalIntegrable F volume a b) (i : Fin 2) :
    IntervalIntegrable (fun s => F s i) volume a b :=
  ⟨(PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integrable_comp hF.1,
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integrable_comp hF.2⟩

/-- Seam (b) U1e leaf 8a: `|R - R_ε|, |I - I_ε| ≤ K √ε`, uniformly in `q` and `y ≥ ε`, with `K = 2 K0`. -/
theorem seamB_uniformBound1201 : U1eA_stmt := by
  intro f hB hF
  obtain ⟨K0, hK0⟩ := hB
  have hval : ∀ (q : Fin 2 → ℝ) (s : ℝ), (![q 0, q 1, s] : SpatialPoint) 2 = s := fun _ _ => rfl
  have hK0nn : 0 ≤ K0 := by
    have h2 : (![0, 0, 1] : SpatialPoint) 2 = 1 := rfl
    have h1 := hK0 (![0, 0, 1] : SpatialPoint) (by rw [h2]; norm_num) 3 (by norm_num)
    rw [h2, Real.sqrt_one, div_one] at h1
    exact (abs_nonneg _).trans h1
  have hb : ∀ (q : Fin 2 → ℝ) (k : ℕ), k < 6 → ∀ s : ℝ, 0 < s →
      |co 2 k f (![q 0, q 1, s] : SpatialPoint)| ≤ K0 / Real.sqrt s := by
    intro q k hk s hs
    have h := hK0 (![q 0, q 1, s] : SpatialPoint) (by rw [hval]; exact hs) k hk
    rwa [hval] at h
  refine ⟨2 * K0, by positivity, ?_⟩
  intro ε y hε hεy q
  have hP := hF q y (hε.trans_le hεy)
  have hR : IntervalIntegrable (fun s => co 2 3 f (![q 0, q 1, s] : SpatialPoint)) volume 0 y :=
    intervalIntegrable_coord1201 hP 0
  have hI : IntervalIntegrable (fun s => co 2 2 f (![q 0, q 1, s] : SpatialPoint)) volume 0 y :=
    intervalIntegrable_coord1201 hP 1
  exact ⟨diff_bound1201 _ K0 ε y hK0nn hε hεy hR (hb q 3 (by norm_num)),
    diff_bound1201 _ K0 ε y hK0nn hε hεy hI (hb q 2 (by norm_num))⟩

end KerRealSeamBUniformBound1201
