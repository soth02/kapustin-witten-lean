import CAngularCoreUnique

/-! # Sixth batch: Hardy slots of an angular limit of a vanishing value sequence are zero

Review 005 accepts `CorePair.unique`: equal smooth value profiles have equal angular outputs.
Plan 006 asks whether that relation survives limits — for `CorePair (f n) (a n)`, `f n → 0` and
`a n → aInf` in the actual `L²(σplus)` spaces, is `aInf = 0`?  This module proves the **Hardy
half** of that question and reduces the whole question to the derivative slots.

Route (checked against the actual definitions):

1. **Norm convergence in `Lp` gives an a.e.-convergent subsequence.**  `Lp` convergence is
   `eLpNorm (f n - g) p μ → 0` (`Lp.tendsto_Lp_iff_tendsto_eLpNorm'`), hence convergence in
   measure (`tendstoInMeasure_of_tendsto_eLpNorm`), hence a strictly monotone subsequence
   converging a.e. (`TendstoInMeasure.exists_seq_tendsto_ae`).  Taking a sub-subsequence gives
   one index sequence along which both the values and the outputs converge a.e.
2. **The Hardy slots are the values divided by the height.**  On the accepted carrier,
   `angularOutput v r u (Sum.inr s) = sliceCoefficient v (polarR r u) s / u₂` and
   `valueOutput v r u s = sliceCoefficient v (polarR r u) s`, so
   `u₂ · angularOutput v r u (inr s) = valueOutput v r u s` for `u ∈ Splus` (where `u₂ > 0`).
   Through `angularRep_represents`, `valueRep_represents` and `ae_restrict_mem` this is a
   `σplus`-a.e. identity between the actual `L²` representatives of any `CorePair`.  Only
   multiplication by the bounded height is used; `1/u₂` is never claimed bounded.
3. **Pass to the limit pointwise.**  Along the common subsequence, `u₂ · a (ns i) u (inr s) =
   f (ns i) u s → 0` and `u₂ · a (ns i) u (inr s) → u₂ · aInf u (inr s)`, so
   `u₂ · aInf u (inr s) = 0`; `u₂ > 0` a.e. on the restricted measure gives `aInf u (inr s) = 0`.

The derivative slots `Sum.inl (s, j)` are **not** handled here: they involve derivatives of
`f n`, which pointwise a.e. convergence of `f n` does not control.  The theorem
`corePair_null_limit_of_derivSlots_ae_zero` states exactly that remaining obligation as an
explicit hypothesis; the plan's unconditional capstone `corePair_null_limit` is *not* declared
in this module (it is recorded as a specification in RESULT.md).
-/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularNullLimit

open MeasureTheory Measure Set Metric Filter
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWPhysPolar KWPhysDeriv KWPhysConeEnergy KWConeFubini KWCSliceJets
open KWCorePolarSupport KWCReview008Completion KWCCoreSupport KWCConeEnergy
open KWRegularityImports KWTargetPerturbation KWAngularCarrier KWValueCarrier KWValueSmooth
open KWAngularSmooth KWAngularCoreUnique
open scoped ENNReal Topology

/-! ## 1. Norm convergence in `Lp` yields an a.e.-convergent subsequence -/

/-- **`Lp`-convergent sequences have a.e.-convergent subsequences** (general `p ≥ 1`). -/
theorem exists_subseq_tendsto_ae {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ℕ → Lp E p μ) (g : Lp E p μ) (h : Tendsto f atTop (𝓝 g)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, Tendsto (fun i => f (ns i) x) atTop (𝓝 (g x)) := by
  have h' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' f g).mp h
  have hp : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hm : TendstoInMeasure μ (fun n => (f n : α → E)) atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm hp (fun n => Lp.aestronglyMeasurable (f n))
      (Lp.aestronglyMeasurable g) h'
  exact hm.exists_seq_tendsto_ae

/-- **Two `Lp`-convergent sequences share an a.e.-convergent subsequence** (sub-subsequence). -/
theorem exists_subseq_tendsto_ae_pair {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ℕ → Lp E p μ) (g : Lp E p μ) (a : ℕ → Lp F p μ) (b : Lp F p μ)
    (hf : Tendsto f atTop (𝓝 g)) (ha : Tendsto a atTop (𝓝 b)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ,
      Tendsto (fun i => f (ns i) x) atTop (𝓝 (g x)) ∧
      Tendsto (fun i => a (ns i) x) atTop (𝓝 (b x)) := by
  obtain ⟨ns, hns, hae⟩ := exists_subseq_tendsto_ae a b ha
  have hf' : Tendsto (fun i => f (ns i)) atTop (𝓝 g) := hf.comp hns.tendsto_atTop
  obtain ⟨ms, hms, hae'⟩ := exists_subseq_tendsto_ae (fun i => f (ns i)) g hf'
  refine ⟨ns ∘ ms, hns.comp hms, ?_⟩
  filter_upwards [hae, hae'] with x hx hx'
  exact ⟨hx', hx.comp hms.tendsto_atTop⟩

/-! ## 2. The Hardy slot is the value slot divided by the height (pointwise, then a.e.) -/

/-- **Height times Hardy slot is the value slot** on `Splus`: `u₂ · (c / u₂) = c` with the
actual `angularOutput`/`valueOutput`.  This is the control anchor: dropping the height factor
`(u : E3) 2 *` leaves the false identity `c / u₂ = c`. -/
theorem height_mul_hardySlot (v : SliceCorrection) (r : ℝ) {u : sphere (0 : E3) 1}
    (hu : u ∈ Splus) (s : Slot) :
    (u : E3) 2 * angularOutput v r u (Sum.inr s) = valueOutput v r u s := by
  have hpos : 0 < (u : E3) 2 := hu
  rw [angularOutput_inr, valueOutput_apply]
  exact mul_div_cancel₀ _ hpos.ne'

/-- **The a.e. Hardy identity for any `CorePair`**, between the actual `L²` representatives. -/
theorem corePair_hardy_ae {f : ValueL2} {a : AngularL2} (h : CorePair f a) (s : Slot) :
    ∀ᵐ (u : sphere (0 : E3) 1) ∂σplus, (u : E3) 2 * a u (Sum.inr s) = f u s := by
  obtain ⟨v, hv, r, -, rfl, rfl⟩ := h
  have hmem : ∀ᵐ u ∂σplus, u ∈ Splus := ae_restrict_mem measurableSet_Splus
  filter_upwards [angularRep_represents hv r, valueRep_represents hv r, hmem] with u hau hfu hu
  have hau' : angularRep hv r u = angularOutput v r u := hau
  have hfu' : valueRep hv r u = valueOutput v r u := hfu
  rw [hau', hfu']
  exact height_mul_hardySlot v r hu s

/-! ## 3. Hardy slots of the limit vanish -/

/-- **Hardy null limit.**  If `CorePair (f n) (a n)`, `f n → 0` and `a n → aInf` in the actual
`L²(σplus)` spaces, then every Hardy slot of `aInf` vanishes `σplus`-a.e.  No common support
cutoff, no uniform distance from the equator, no bounded inverse height, no derivative
convergence beyond the stated `AngularL2` convergence is assumed; sampling radii and core
witnesses may vary with `n`. -/
theorem hardySlot_ae_zero_of_null_limit {f : ℕ → ValueL2} {a : ℕ → AngularL2}
    {aInf : AngularL2} (hcore : ∀ n, CorePair (f n) (a n))
    (hf : Tendsto f atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 aInf)) (s : Slot) :
    ∀ᵐ u ∂σplus, aInf u (Sum.inr s) = 0 := by
  obtain ⟨ns, -, hae⟩ := exists_subseq_tendsto_ae_pair f 0 a aInf hf ha
  have hrel : ∀ᵐ (u : sphere (0 : E3) 1) ∂σplus, ∀ n, (u : E3) 2 * a n u (Sum.inr s) = f n u s :=
    ae_all_iff.mpr (fun n => corePair_hardy_ae (hcore n) s)
  have hmem : ∀ᵐ u ∂σplus, u ∈ Splus := ae_restrict_mem measurableSet_Splus
  have hzero : ∀ᵐ u ∂σplus, (0 : ValueL2) u = 0 := Lp.coeFn_zero ValueVec 2 σplus
  filter_upwards [hae, hrel, hmem, hzero] with u hu hrelu hmemu h0
  obtain ⟨hfu, hau⟩ := hu
  have hpos : 0 < (u : E3) 2 := hmemu
  have hcs : Continuous (fun x : ValueVec => x s) := continuous_apply s
  have hca : Continuous (fun x : AngularValue => x (Sum.inr s)) := continuous_apply (Sum.inr s)
  have h1 : Tendsto (fun i => f (ns i) u s) atTop (𝓝 ((0 : ValueL2) u s)) :=
    (hcs.tendsto _).comp hfu
  have h2 : Tendsto (fun i => (u : E3) 2 * a (ns i) u (Sum.inr s)) atTop
      (𝓝 ((u : E3) 2 * aInf u (Sum.inr s))) :=
    ((hca.tendsto _).comp hau).const_mul _
  have h3 : (fun i => (u : E3) 2 * a (ns i) u (Sum.inr s)) = fun i => f (ns i) u s :=
    funext (fun i => hrelu (ns i))
  rw [h3] at h2
  have h4 : (u : E3) 2 * aInf u (Sum.inr s) = (0 : ValueL2) u s := tendsto_nhds_unique h2 h1
  have h5 : (0 : ValueL2) u s = 0 := by rw [h0]; simp
  rw [h5] at h4
  exact (mul_eq_zero.mp h4).resolve_left hpos.ne'

/-! ## 4. Reassembly: the capstone reduces to the derivative slots -/

/-- An element of the actual `AngularL2` is zero once every finite slot vanishes a.e. -/
theorem angular_eq_zero_of_slots_ae_zero {b : AngularL2}
    (h : ∀ i, ∀ᵐ u ∂σplus, b u i = 0) : b = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have h' : ∀ᵐ u ∂σplus, ∀ i, b u i = 0 := ae_all_iff.mpr h
  filter_upwards [h'] with u hu
  refine PiLp.ext (fun i => ?_)
  rw [hu i]; simp

/-- **Reduction of the null-limit capstone to the derivative slots.**  With the Hardy slots
closed above, `aInf = 0` follows from a.e. vanishing of the `(s, j)` derivative slots of `aInf`.
That hypothesis is the open annular-lift obligation of plan 006; it is *not* proved here. -/
theorem corePair_null_limit_of_derivSlots_ae_zero {f : ℕ → ValueL2} {a : ℕ → AngularL2}
    {aInf : AngularL2} (hcore : ∀ n, CorePair (f n) (a n))
    (hf : Tendsto f atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 aInf))
    (hderiv : ∀ (s : Slot) (j : Fin 3), ∀ᵐ u ∂σplus, aInf u (Sum.inl (s, j)) = 0) :
    aInf = 0 := by
  refine angular_eq_zero_of_slots_ae_zero (fun i => ?_)
  rcases i with ⟨s, j⟩ | s
  · exact hderiv s j
  · exact hardySlot_ae_zero_of_null_limit hcore hf ha s

end KWAngularNullLimit

#print axioms KWAngularNullLimit.exists_subseq_tendsto_ae
#print axioms KWAngularNullLimit.exists_subseq_tendsto_ae_pair
#print axioms KWAngularNullLimit.height_mul_hardySlot
#print axioms KWAngularNullLimit.corePair_hardy_ae
#print axioms KWAngularNullLimit.hardySlot_ae_zero_of_null_limit
#print axioms KWAngularNullLimit.angular_eq_zero_of_slots_ae_zero
#print axioms KWAngularNullLimit.corePair_null_limit_of_derivSlots_ae_zero
