import Input2AngularCoreSubmodule336
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff ENNReal BigOperators Topology
namespace Input2SphereSmoothHeightApprox341

/-- For any `δ : ℝ` and globally real-smooth `f : Euc3 → CValue`, the height-cutoff
product `q ↦ Real.smoothTransition ((q 2 - δ) / δ) • f q` is globally real-smooth. -/
theorem smooth_height_cutoff_contDiff
    (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f) (δ : ℝ) :
    ContDiff ℝ ∞ (fun q : Euc3 =>
      Real.smoothTransition ((q (2 : Fin 3) - δ) / δ) • f q) := by
  have hq2 : ContDiff ℝ ∞ (fun q : Euc3 => q (2 : Fin 3)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hlin : ContDiff ℝ ∞ (fun q : Euc3 => (q (2 : Fin 3) - δ) / δ) := by
    simpa only [div_eq_mul_inv] using (hq2.sub contDiff_const).mul contDiff_const
  exact (Real.smoothTransition.contDiff.comp hlin).smul hf

/-- For `0 < δ` and `q 2 ≤ δ`, the height-cutoff product vanishes at `q`. -/
theorem smooth_height_cutoff_eq_zero_of_le
    (f : Euc3 → CValue) {δ : ℝ} (hδ : 0 < δ) {q : Euc3}
    (hq : q (2 : Fin 3) ≤ δ) :
    Real.smoothTransition ((q (2 : Fin 3) - δ) / δ) • f q = 0 := by
  have hle : (q (2 : Fin 3) - δ) / δ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) hδ.le
  rw [Real.smoothTransition.zero_of_nonpos hle, zero_smul]

/-- For `0 < δ` and `2 * δ ≤ q 2`, the height-cutoff product equals `f q`. -/
theorem smooth_height_cutoff_eq_self_of_two_mul_le
    (f : Euc3 → CValue) {δ : ℝ} (hδ : 0 < δ) {q : Euc3}
    (hq : 2 * δ ≤ q (2 : Fin 3)) :
    Real.smoothTransition ((q (2 : Fin 3) - δ) / δ) • f q = f q := by
  have h1 : 1 ≤ (q (2 : Fin 3) - δ) / δ := by
    have hsub : δ ≤ q (2 : Fin 3) - δ := by linarith
    have hmul := mul_le_mul_of_nonneg_right hsub (inv_nonneg.mpr hδ.le)
    rwa [mul_inv_cancel₀ hδ.ne', ← div_eq_mul_inv] at hmul
  rw [Real.smoothTransition.one_of_one_le h1, one_smul]

/-- For `0 < δ`, the full-sphere topological support of the height-cutoff product is
contained in `{n : Sphere3 | δ ≤ (n : Euc3) 2}`. -/
theorem smooth_height_cutoff_tsupport_subset
    (f : Euc3 → CValue) {δ : ℝ} (hδ : 0 < δ) :
    tsupport (fun n : Sphere3 =>
      Real.smoothTransition (((n : Euc3) (2 : Fin 3) - δ) / δ) • f (n : Euc3)) ⊆
      {n : Sphere3 | δ ≤ (n : Euc3) (2 : Fin 3)} := by
  have hclosed : IsClosed {n : Sphere3 | δ ≤ (n : Euc3) (2 : Fin 3)} :=
    isClosed_le continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
  have hsupp : Function.support (fun n : Sphere3 =>
      Real.smoothTransition (((n : Euc3) (2 : Fin 3) - δ) / δ) • f (n : Euc3)) ⊆
      {n : Sphere3 | δ ≤ (n : Euc3) (2 : Fin 3)} := by
    intro n hn
    rw [Function.mem_support] at hn
    change δ ≤ (n : Euc3) (2 : Fin 3)
    by_contra hlt
    exact hn (smooth_height_cutoff_eq_zero_of_le f hδ (le_of_not_ge hlt))
  exact closure_minimal hsupp hclosed

/-- Pointwise norm-square bound for the height-cutoff error at any `q : Euc3`. -/
theorem smooth_height_cutoff_sub_norm_sq_le
    (f : Euc3 → CValue) (δ : ℝ) (q : Euc3) :
    ‖Real.smoothTransition ((q (2 : Fin 3) - δ) / δ) • f q - f q‖ ^ 2 ≤ ‖f q‖ ^ 2 := by
  have hsub : Real.smoothTransition ((q (2 : Fin 3) - δ) / δ) • f q - f q =
      (Real.smoothTransition ((q (2 : Fin 3) - δ) / δ) - 1) • f q := by
    rw [sub_smul, one_smul]
  have habs : |Real.smoothTransition ((q (2 : Fin 3) - δ) / δ) - 1| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [Real.smoothTransition.nonneg ((q (2 : Fin 3) - δ) / δ)],
      by linarith [Real.smoothTransition.le_one ((q (2 : Fin 3) - δ) / δ)]⟩
  have hnorm : ‖Real.smoothTransition ((q (2 : Fin 3) - δ) / δ) • f q - f q‖ ≤ ‖f q‖ := by
    rw [hsub, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg (f q)) habs
  simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hnorm

/-- The shrinking cutoff sequence `δ_k = 1 / (k + 9) ∈ (0, 1/8)`. -/
noncomputable def δSeq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 9)

theorem δSeq_pos (k : ℕ) : 0 < δSeq k := by
  unfold δSeq
  positivity

theorem δSeq_lt_one_eighth (k : ℕ) : δSeq k < (1 / 8 : ℝ) := by
  unfold δSeq
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hpos : (0 : ℝ) < (k : ℝ) + 9 := by positivity
  have hlt : (8 : ℝ) * ((k : ℝ) + 9)⁻¹ < ((k : ℝ) + 9) * ((k : ℝ) + 9)⁻¹ :=
    mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hpos)
  rw [mul_inv_cancel₀ hpos.ne', ← one_div] at hlt
  linarith

/-- At every positive-height point `0 < q 2`, the cutoff error along `δSeq` is eventually zero. -/
theorem eventually_cutoff_sub_norm_sq_eq_zero
    (f : Euc3 → CValue) {q : Euc3} (hq : 0 < q (2 : Fin 3)) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ‖Real.smoothTransition ((q (2 : Fin 3) - δSeq k) / δSeq k) • f q - f q‖ ^ 2 = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / q (2 : Fin 3))
  rw [Filter.eventually_atTop]
  refine ⟨N, fun k hk => ?_⟩
  have hkR : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hpos : (0 : ℝ) < (k : ℝ) + 9 := by positivity
  have h1 : 2 / q (2 : Fin 3) ≤ (k : ℝ) + 9 := by linarith
  have h2 : 2 ≤ q (2 : Fin 3) * ((k : ℝ) + 9) := by
    have hm := mul_le_mul_of_nonneg_left h1 hq.le
    rwa [mul_div_cancel₀ 2 hq.ne'] at hm
  have h3 : 2 * δSeq k ≤ q (2 : Fin 3) := by
    have hm := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hpos.le)
    rw [mul_inv_cancel_right₀ hpos.ne'] at hm
    simpa only [δSeq, one_div] using hm
  rw [smooth_height_cutoff_eq_self_of_two_mul_le f (δSeq_pos k) h3, sub_self, norm_zero,
    sq, mul_zero]

/-- An `L²` norm bound from an integral norm-square bound for genuine `MemLp 2` witnesses. -/
theorem toLp_sub_norm_lt_of_integral_norm_sq_lt
    {s t : Sphere3 → CValue}
    {μ : Measure Sphere3}
    (hs : MemLp s 2 μ) (ht : MemLp t 2 μ)
    {ε : ℝ} (hε : 0 < ε)
    (hInt : ∫ n : Sphere3, ‖s n - t n‖ ^ 2 ∂μ < ε ^ 2) :
    ‖hs.toLp s - ht.toLp t‖ < ε := by
  have hsub : hs.toLp s - ht.toLp t = (hs.sub ht).toLp (s - t) :=
    (MemLp.toLp_sub hs ht).symm
  rw [hsub, Lp.norm_toLp,
    MemLp.eLpNorm_eq_integral_rpow_norm (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)
      (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ∞) (hs.sub ht),
    ENNReal.toReal_ofNat]
  have hfun : (fun n : Sphere3 => ‖(s - t) n‖ ^ (2 : ℝ)) =
      (fun n : Sphere3 => ‖s n - t n‖ ^ 2) := by
    funext n
    change ‖s n - t n‖ ^ (2 : ℝ) = ‖s n - t n‖ ^ 2
    exact Real.rpow_two _
  rw [hfun]
  have hint_nonneg : 0 ≤ ∫ n : Sphere3, ‖s n - t n‖ ^ 2 ∂μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nonneg _),
    Real.rpow_inv_lt_iff_of_pos hint_nonneg hε.le two_pos, Real.rpow_two]
  exact hInt

theorem smooth_height_cutoff_approx
    (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f) :
    let sigmaPlus : Measure Sphere3 :=
      (volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}
    ∀ (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2 sigmaPlus)
      (ε : ℝ), 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ δ < (1 / 8 : ℝ) ∧
        let g : Euc3 → CValue := fun q =>
          Real.smoothTransition ((q (2 : Fin 3) - δ) / δ) • f q
        (ContDiff ℝ ∞ g ∧
          tsupport (fun n : Sphere3 => g (n : Euc3)) ⊆
            {n : Sphere3 | δ ≤ (n : Euc3) (2 : Fin 3)}) ∧
        ∃ hg : MemLp (fun n : Sphere3 => g (n : Euc3)) 2 sigmaPlus,
          ‖hg.toLp (fun n : Sphere3 => g (n : Euc3)) -
            hi.toLp (fun n : Sphere3 => f (n : Euc3))‖ < ε := by
  intro sigmaPlus hi ε hε
  haveI : CompactSpace Sphere3 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc3) 1)
  have hcont_f : Continuous (fun n : Sphere3 => f (n : Euc3)) :=
    hf.continuous.comp continuous_subtype_val
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_f.continuousOn
  let F : ℕ → Sphere3 → ℝ := fun k n =>
    ‖Real.smoothTransition (((n : Euc3) (2 : Fin 3) - δSeq k) / δSeq k) • f (n : Euc3) -
      f (n : Euc3)‖ ^ 2
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) sigmaPlus := by
    intro k
    have hcont_gk : Continuous (fun n : Sphere3 =>
        Real.smoothTransition (((n : Euc3) (2 : Fin 3) - δSeq k) / δSeq k) • f (n : Euc3)) :=
      (smooth_height_cutoff_contDiff f hf (δSeq k)).continuous.comp continuous_subtype_val
    exact (((hcont_gk.sub hcont_f).norm).pow 2).aestronglyMeasurable
  have hbound_int : Integrable (fun _ : Sphere3 => M ^ 2) sigmaPlus :=
    integrable_const (M ^ 2)
  have hF_bound : ∀ k : ℕ, ∀ᵐ n ∂sigmaPlus, ‖F k n‖ ≤ M ^ 2 := by
    intro k
    refine Filter.Eventually.of_forall (fun n => ?_)
    have hnonneg : 0 ≤ F k n := sq_nonneg _
    rw [Real.norm_of_nonneg hnonneg]
    have hle1 : F k n ≤ ‖f (n : Euc3)‖ ^ 2 :=
      smooth_height_cutoff_sub_norm_sq_le f (δSeq k) (n : Euc3)
    have hfn : ‖f (n : Euc3)‖ ≤ M := hM n (Set.mem_univ n)
    have hle2 : ‖f (n : Euc3)‖ ^ 2 ≤ M ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hfn
    exact hle1.trans hle2
  have hF_lim : ∀ᵐ n ∂sigmaPlus,
      Filter.Tendsto (fun k : ℕ => F k n) Filter.atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem Input2AngularActionClass332.measurableSet_pos_height]
      with n hn
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutoff_sub_norm_sq_eq_zero f hn] with k hk
    exact hk.symm
  have htend : Filter.Tendsto (fun k : ℕ => ∫ n : Sphere3, F k n ∂sigmaPlus)
      Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using
      MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ : Sphere3 => M ^ 2) hF_meas hbound_int hF_bound hF_lim
  have hev : ∀ᶠ k : ℕ in Filter.atTop, ∫ n : Sphere3, F k n ∂sigmaPlus < ε ^ 2 :=
    htend.eventually (Iio_mem_nhds (sq_pos_of_pos hε))
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hev
  have hk_lt : ∫ n : Sphere3, F k n ∂sigmaPlus < ε ^ 2 := hk k le_rfl
  let g : Euc3 → CValue := fun q =>
    Real.smoothTransition ((q (2 : Fin 3) - δSeq k) / δSeq k) • f q
  have hg_smooth : ContDiff ℝ ∞ g := smooth_height_cutoff_contDiff f hf (δSeq k)
  have hg_supp : tsupport (fun n : Sphere3 => g (n : Euc3)) ⊆
      {n : Sphere3 | δSeq k ≤ (n : Euc3) (2 : Fin 3)} :=
    smooth_height_cutoff_tsupport_subset f (δSeq_pos k)
  have hg_mem : MemLp (fun n : Sphere3 => g (n : Euc3)) 2 sigmaPlus :=
    Input2AngularCoreSubmodule336.smooth_restriction_memLp g hg_smooth
  refine ⟨δSeq k, δSeq_pos k, δSeq_lt_one_eighth k, ⟨hg_smooth, hg_supp⟩, hg_mem, ?_⟩
  exact toLp_sub_norm_lt_of_integral_norm_sq_lt hg_mem hi hε hk_lt

end Input2SphereSmoothHeightApprox341
