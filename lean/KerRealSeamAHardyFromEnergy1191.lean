import KerRealSectorTwoSeamAdapter1183

/-!
# J10 seam (a) unit SA1 (1191): the Hardy integral is finite under finite sector-2 energy

Port of accepted Written 1172 PROOF §2 Step A. `Hardy1172` is restated verbatim from the accepted
contract source `KerRealSeamAPortContract1186.lean:43-44` (this module does NOT import that contract).

* `inner_e1191`, `proj2_norm_sq1191`: the six sector-2 coordinates are orthonormal, so
  `‖proj 2 f z‖² = Σ_{k<6} (co 2 k f z)²` (the shape of the sector-3 `proj3_norm_sq`, restated).
* `normSq_div_le_spatialDensity1191`: for every `v` and every `z`,
  `‖v z‖² / (z 2)² ≤ spatialDensity (decode v) z` (drop the derivative squares).
* `seamA_SA1_hardyFromEnergy1191`: the contract unit SA1, by `Integrable.mono'`.
-/

set_option autoImplicit false

namespace KerRealSeamAHardyFromEnergy1191

open MeasureTheory Set
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation
open KerRealSectorTwoSeamAdapter1183

/-- The `Hd(f) < ∞` clause of accepted Written 1172 (i) (verbatim from contract src :43-44). -/
def Hardy1172 (f : Field) : Prop :=
  Integrable (fun z : SpatialPoint => (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2) spatialMeasure

theorem sectorBasis2_eq1191 : sectorBasis 2 =
    [a 1 0, a 2 0, a 3 0, b 0 0, rt (b 1 1) (b 2 2), rt (b 1 2) (-b 2 1)] := rfl

theorem e_apply1191 (t : Fin 2) (i : Fin 4) (k : Fin 3)
    (s : Fin 2 × (Fin 4 × Fin 3)) : KWJoinObjects796.e t i k s = if s = (t, (i, k)) then 1 else 0 := rfl

set_option maxHeartbeats 400000 in
theorem inner_e1191 (x : FieldValue) (t : Fin 2) (i : Fin 4) (k : Fin 3) :
    @inner ℝ FieldValue _ x (KWJoinObjects796.e t i k) = x (t, (i, k)) := by
  fin_cases t <;> fin_cases i <;> fin_cases k <;>
    simp [PiLp.inner_apply, KWJoinObjects796.e, Fintype.sum_prod_type, Fin.sum_univ_succ]

set_option maxHeartbeats 800000 in
/-- Orthonormality of the literal sector-2 basis: `‖proj 2 f z‖² = Σ_{k<6} (co 2 k f z)²`. -/
theorem proj2_norm_sq1191 (f : Field) (z : SpatialPoint) :
    ‖proj 2 f z‖ ^ 2 = ∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [proj, projValue, sectorBasis2_eq1191,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [co, sectorBasis2_eq1191,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp [rt, a, b, inner_e1191,
    inner_smul_right, inner_add_right, inner_neg_right,
    PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    e_apply1191, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Real.norm_eq_abs, sq_abs]
  have hr2 : (Real.sqrt 2)⁻¹ ^ 2 = (1/2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hr4 : (Real.sqrt 2)⁻¹ ^ 4 = (1/4 : ℝ) := by
    calc
      _ = ((Real.sqrt 2)⁻¹ ^ 2) ^ 2 := by ring
      _ = _ := by rw [hr2]; norm_num
  ring_nf
  norm_num [hr2, hr4] <;> ring

/-- The slot part of the spatial energy density: `‖v z‖² / (z 2)² ≤ spatialDensity (decode v) z`,
for every `v` and every `z` (at `z 2 = 0` the left side is `0`). -/
theorem normSq_div_le_spatialDensity1191 (v : SpatialPoint → FieldValue) (z : SpatialPoint) :
    ‖v z‖ ^ 2 / (z 2) ^ 2 ≤ KWA3SliceEnergy.spatialDensity (decode v) z := by
  have h1 : ‖v z‖ ^ 2 = ∑ s : Fin 2 × (Fin 4 × Fin 3), (v z s) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have h2 : ‖v z‖ ^ 2 / (z 2) ^ 2 =
      (∑ i : Fin 4, ∑ k : Fin 3, (v z (0, (i, k)) / z 2) ^ 2) +
        ∑ i : Fin 4, ∑ k : Fin 3, (v z (1, (i, k)) / z 2) ^ 2 := by
    rw [h1]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, div_pow, add_div, Finset.sum_div]
  rw [h2]
  simp only [KWA3SliceEnergy.spatialDensity, KWA3SliceEnergy.fieldSpatialDensity, decode]
  apply add_le_add
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
      le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
      le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The Hardy integrand is a.e.-strongly measurable for `spatialMeasure` (from continuity on `spatialH`). -/
theorem hardyIntegrand_aestronglyMeasurable1191 (f : Field) (hf : ContinuousOn f spatialH) :
    AEStronglyMeasurable
      (fun z : SpatialPoint => (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2) spatialMeasure := by
  have hco : ∀ k : ℕ, ContinuousOn (fun z => co 2 k f z) spatialH := fun k =>
    hf.inner continuousOn_const
  have hnum : ContinuousOn (fun z => ∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) spatialH :=
    continuousOn_finset_sum _ fun k _ => (hco k).pow 2
  have hden : ContinuousOn (fun z : SpatialPoint => (z 2) ^ 2) spatialH :=
    ((continuous_apply 2).pow 2).continuousOn
  have hc : ContinuousOn
      (fun z : SpatialPoint => (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2) spatialH :=
    hnum.div hden fun z hz => pow_ne_zero 2 (ne_of_gt hz)
  have hmeas : MeasurableSet spatialH :=
    (isOpen_lt continuous_const (continuous_apply 2)).measurableSet
  haveI : SecondCountableTopologyEither SpatialPoint ℝ := ⟨Or.inl inferInstance⟩
  exact hc.aestronglyMeasurable hmeas

/-- **SA1** (1172 §2 Step A): `Hd(f) < ∞` from `hE` (`hf` only for measurability). -/
theorem seamA_SA1_hardyFromEnergy1191 :
    ∀ f : Field, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH →
      Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure →
      Hardy1172 f := by
  intro f hf hE
  refine hE.mono' (hardyIntegrand_aestronglyMeasurable1191 f hf.continuousOn) ?_
  refine Filter.Eventually.of_forall fun z => ?_
  have hnn : 0 ≤ (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2 :=
    div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, ← proj2_norm_sq1191]
  exact normSq_div_le_spatialDensity1191 (proj 2 f) z

end KerRealSeamAHardyFromEnergy1191
