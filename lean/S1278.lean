import PlanVV267
import Mathlib.MeasureTheory.Function.L2Space

/-!
# STATIC-SZA-PLANVV-S1-Lean (job static-sza-planvv-s1-lean-278)

244 S1 in Lean: for a countable Hilbert basis `b` of `K`, the coefficient map
`g ↦ (k ↦ ⟪b k, g ·⟫)` is a unitary `L²(ℝ;K) ≃ₗᵢ ℓ²(ι; L²(ℝ;ℂ))` (`KWPlanVV267.CoordUnitary K`).
Parseval under the integral (`lintegral_tsum`) gives the isometry; surjectivity uses that the range
is closed and contains every `lp.single k h` (`lp.hasSum_single`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace KWS1278

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- ENNReal form of the square of an `L²(ℝ)` norm. -/
theorem ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    (f : MeasureTheory.Lp E 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ t, ‖(f : ℝ → E) t‖ₑ ^ (2 : ℝ) := by
  have h := MeasureTheory.Lp.eLpNorm_ne_top f
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm two_ne_zero ENNReal.ofNat_ne_top] at h
  rw [MeasureTheory.Lp.norm_def, MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm two_ne_zero
    ENNReal.ofNat_ne_top, ← ENNReal.toReal_pow, ENNReal.ofReal_toReal (ENNReal.pow_ne_top h),
    ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

variable {ι : Type} [Countable ι] (b : HilbertBasis ι ℂ K)

omit [Countable ι] in
/-- Pointwise Parseval in `ℝ≥0∞`. -/
theorem parseval_pt (x : K) :
    ∑' k, ‖(inner (b k) x : ℂ)‖ₑ ^ (2 : ℝ) = ‖x‖ₑ ^ (2 : ℝ) := by
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr x)
  have hs := lp.memℓp (b.repr x) |>.summable (p := 2) (by norm_num)
  rw [b.repr.norm_map] at h1
  simp only [b.repr_apply_apply, ENNReal.toReal_ofNat] at h1 hs
  calc ∑' k, ‖(inner (b k) x : ℂ)‖ₑ ^ (2 : ℝ)
      = ∑' k, ENNReal.ofReal (‖(inner (b k) x : ℂ)‖ ^ (2 : ℝ)) := tsum_congr fun k => by
        rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    _ = ENNReal.ofReal (∑' k, ‖(inner (b k) x : ℂ)‖ ^ (2 : ℝ)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs).symm
    _ = ‖x‖ₑ ^ (2 : ℝ) := by
        rw [← h1, ← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]

/-- The `k`-th coefficient of `g`, as an element of `L²(ℝ;ℂ)`. -/
noncomputable def coordFun
    (g : MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (k : ι) :
    MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
  ContinuousLinearMap.compLpL 2 _ (innerSL ℂ (b k)) g

theorem coordFun_ae (g : MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (k : ι) : (coordFun b g k : ℝ → ℂ) =ᵐ[MeasureTheory.volume]
      fun t : ℝ => (inner (b k) ((g : ℝ → K) t) : ℂ) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLp' (innerSL ℂ (b k)) g] with t ht
  change (((innerSL ℂ (b k)).compLp g : ℝ → ℂ)) t = _
  rw [ht, innerSL_apply]

/-- Parseval under the integral. -/
theorem hasSum_coordFun (g : MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    HasSum (fun k => ‖coordFun b g k‖ ^ 2) (‖g‖ ^ 2) := by
  have hE : ∑' k, ENNReal.ofReal (‖coordFun b g k‖ ^ 2) = ENNReal.ofReal (‖g‖ ^ 2) := by
    have hm : ∀ k : ι, AEMeasurable
        (fun t : ℝ => ‖(inner (b k) ((g : ℝ → K) t) : ℂ)‖ₑ ^ (2 : ℝ)) MeasureTheory.volume :=
      fun k => ((MeasureTheory.aestronglyMeasurable_const.inner
        (MeasureTheory.Lp.aestronglyMeasurable g)).enorm).pow_const _
    calc ∑' k, ENNReal.ofReal (‖coordFun b g k‖ ^ 2)
        = ∑' k, ∫⁻ t, ‖(inner (b k) ((g : ℝ → K) t) : ℂ)‖ₑ ^ (2 : ℝ) := tsum_congr fun k => by
          rw [ofReal_norm_sq]
          refine MeasureTheory.lintegral_congr_ae ?_
          filter_upwards [coordFun_ae b g k] with t ht
          rw [ht]
      _ = ∫⁻ t, ∑' k, ‖(inner (b k) ((g : ℝ → K) t) : ℂ)‖ₑ ^ (2 : ℝ) :=
          (MeasureTheory.lintegral_tsum hm).symm
      _ = ∫⁻ t, ‖(g : ℝ → K) t‖ₑ ^ (2 : ℝ) := by simp_rw [parseval_pt b]
      _ = ENNReal.ofReal (‖g‖ ^ 2) := (ofReal_norm_sq g).symm
  have hne : ∀ k, ENNReal.ofReal (‖coordFun b g k‖ ^ 2) ≠ ⊤ := fun k => ENNReal.ofReal_ne_top
  have hsum := ENNReal.summable_toReal (f := fun k => ENNReal.ofReal (‖coordFun b g k‖ ^ 2))
    (by rw [hE]; exact ENNReal.ofReal_ne_top)
  have htsum := ENNReal.tsum_toReal_eq hne
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at hsum htsum
  rw [hE, ENNReal.toReal_ofReal (sq_nonneg _)] at htsum
  rw [htsum]
  exact hsum.hasSum

theorem memℓp_coordFun (g : MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    Memℓp (fun k => coordFun b g k) 2 := by
  refine memℓp_gen ?_
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (hasSum_coordFun b g).summable

/-- The coefficient map as a linear isometry. -/
noncomputable def coordLI :
    MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) →ₗᵢ[ℂ]
      lp (fun _ : ι => MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) 2 where
  toFun g := ⟨fun k => coordFun b g k, memℓp_coordFun b g⟩
  map_add' f g := lp.ext (funext fun k => by
    simp only [coordFun, map_add]; rfl)
  map_smul' c f := lp.ext (funext fun k => by
    simp only [coordFun, map_smul]; rfl)
  norm_map' g := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (⟨fun k => coordFun b g k, memℓp_coordFun b g⟩ :
        lp (fun _ : ι => MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) 2)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [(hasSum_coordFun b g).tsum_eq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- `h(t) • b k`, the preimage of `lp.single k h`. -/
noncomputable def lift (k : ι) (h : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
  ContinuousLinearMap.compLpL 2 _ (ContinuousLinearMap.toSpanSingleton ℂ (b k)) h

theorem coordLI_lift [DecidableEq ι] (k : ι)
    (h : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    coordLI b (lift b k h) = lp.single 2 k h := by
  refine lp.ext (funext fun j => ?_)
  change coordFun b (lift b k h) j = _
  rw [lp.single_apply, Pi.single_apply]
  have hL : ((lift b k h : MeasureTheory.Lp K 2 _) : ℝ → K) =ᵐ[MeasureTheory.volume]
      fun t => (h : ℝ → ℂ) t • b k := by
    filter_upwards [ContinuousLinearMap.coeFn_compLp' (ContinuousLinearMap.toSpanSingleton ℂ (b k)) h]
      with t ht
    change (((ContinuousLinearMap.toSpanSingleton ℂ (b k)).compLp h : ℝ → K)) t = _
    rw [ht, ContinuousLinearMap.toSpanSingleton_apply]
  have hbb := orthonormal_iff_ite.1 b.orthonormal j k
  split_ifs with hjk
  · refine MeasureTheory.Lp.ext ?_
    filter_upwards [coordFun_ae b (lift b k h) j, hL] with t h1 h2
    rw [h1, h2, inner_smul_right, hbb, if_pos hjk, mul_one]
  · refine MeasureTheory.Lp.ext ?_
    filter_upwards [coordFun_ae b (lift b k h) j, hL,
      MeasureTheory.Lp.coeFn_zero ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)] with t h1 h2 h3
    rw [h1, h2, h3, inner_smul_right, hbb, if_neg hjk, mul_zero]; rfl

theorem coordLI_surjective [CompleteSpace K] : Function.Surjective (coordLI b) := by
  classical
  intro f
  have hcl : IsClosed (Set.range (coordLI b)) :=
    (coordLI b).isometry.isClosedEmbedding.isClosed_range
  have hmem : ∀ s : Finset ι, ∑ i ∈ s, lp.single 2 i (f i) ∈ Set.range (coordLI b) := by
    intro s
    refine ⟨∑ i ∈ s, lift b i (f i), ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => coordLI_lift b i (f i)
  exact hcl.mem_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top f) (Filter.Eventually.of_forall hmem)

include b in
/-- **244 S1 for a given countable Hilbert basis.** -/
theorem coordUnitary_of_basis [CompleteSpace K] : KWPlanVV267.CoordUnitary K :=
  ⟨ι, inferInstance, b, LinearIsometryEquiv.ofSurjective (coordLI b) (coordLI_surjective b),
    fun g k => coordFun_ae b g k⟩

end KWS1278

namespace KWS1278

/-- An orthonormal set of a separable inner product space is countable (balls of radius `1/2`). -/
theorem countable_of_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [TopologicalSpace.SeparableSpace E] (w : Set E) (hw : Orthonormal ℂ (Subtype.val : w → E)) :
    w.Countable := by
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun x => Metric.ball x (1 / 2)) ?_
    (fun _ _ => Metric.isOpen_ball) (fun x _ => ⟨x, Metric.mem_ball_self (by norm_num)⟩)
  intro x hx y hy hxy
  refine Metric.ball_disjoint_ball ?_
  have h1 : ‖x‖ = 1 := hw.1 ⟨x, hx⟩
  have h2 : ‖y‖ = 1 := hw.1 ⟨y, hy⟩
  have h0 : (inner x y : ℂ) = 0 := hw.2 (i := ⟨x, hx⟩) (j := ⟨y, hy⟩) (fun h => hxy (congrArg Subtype.val h))
  have hsq : ‖x - y‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, h1, h2, h0]; simp; norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x - y)]

/-- A countable Hilbert basis reindexed by a `Type`-valued index (a subset of `ℕ`). -/
theorem exists_countable_hilbertBasis_type0 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] :
    ∃ (ι : Type) (_ : Countable ι), Nonempty (HilbertBasis ι ℂ E) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ E
  have ho : Orthonormal ℂ (Subtype.val : w → E) := hb ▸ b.orthonormal
  haveI : Countable w := (countable_of_orthonormal w ho).to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat w
  let e : w ≃ Set.range f := Equiv.ofInjective f hf
  refine ⟨Set.range f, inferInstance, ⟨HilbertBasis.mk (v := fun i => b (e.symm i))
    (b.orthonormal.comp e.symm e.symm.injective) ?_⟩⟩
  have hr : Set.range (fun i => b (e.symm i)) = Set.range b := e.symm.surjective.range_comp b
  rw [hr, b.dense_span]

/-- **244 S1 (i)**: every separable complex Hilbert space `K` (any universe) satisfies `CoordUnitary K`. -/
theorem coordUnitary_of_separable (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K] : KWPlanVV267.CoordUnitary K := by
  obtain ⟨ι, hι, ⟨b⟩⟩ := exists_countable_hilbertBasis_type0 (E := K)
  exact coordUnitary_of_basis b

/-- Consumer (C1): `PlanVV K` from `PlanVV ℂ` for every separable `K`, with no `CoordUnitary` hypothesis. -/
theorem planVV_of_scalar_separable (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K] (hC : KWSzaD7251.PlanVV ℂ) :
    KWSzaD7251.PlanVV K :=
  KWPlanVV267.planVV_of_scalar_coord K hC (coordUnitary_of_separable K)

end KWS1278
