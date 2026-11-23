/-
Packet 087, helper lane B: the geometric / tail side of the frozen Fejer kernel.

Everything here is proved from the FROZEN definitions of `KernelData087`
(`S087`, `K087`) and the accepted suppliers
`KWProjectionAction081.phase_zero081`, `KWProjectionAction081.phase_add081`,
`KWAction084.continuous_character084`.  Lane A's Fourier identity is NOT used.

Route:
  1. the partial character sum is the geometric sum  (`partial_sum_geom087`);
  2. `‖Phase066 θ‖ = 1` gives `‖S_N‖ ≤ 2/‖1 - q‖`, hence the pointwise
     geometric bound `kernel_geometric_bound087`;
  3. `‖1 - Phase066 θ‖² = 2 - 2 cos θ` and antitonicity of `cos` on `[0, π]`
     (plus the `2π - θ` reflection) give the explicit positive denominator
     lower bound `phase_sub_one_lower087` on `[δ, 2π - δ]`;
  4. squeezing the normalized integral between `0` and `B/(N+1)` gives
     `kernel_tail_tendsto087`.
-/
import KernelData087

set_option autoImplicit false

noncomputable section

namespace KWKernelTail087

/-! ### 0. Scalar phase facts. -/

/-- The character is the `k`-th power of the phase. -/
theorem phase_pow087 (k : ℕ) (θ : ℝ) :
    KWPole066.Phase066 ((k : ℝ) * θ) = KWPole066.Phase066 θ ^ k := by
  simp only [KWPole066.Phase066]
  rw [show ((((k : ℝ) * θ : ℝ)) : ℂ) * Complex.I = (k : ℂ) * ((θ : ℂ) * Complex.I) by
    push_cast; ring]
  exact Complex.exp_nat_mul _ k

/-- The phase is unimodular. -/
theorem phase_norm087 (θ : ℝ) : ‖KWPole066.Phase066 θ‖ = 1 := by
  simp only [KWPole066.Phase066]
  exact Complex.norm_exp_ofReal_mul_I θ

/-! ### 1. The geometric sum. -/

/-- the partial sum is the geometric sum -/
theorem partial_sum_geom087 (N : ℕ) (θ : ℝ) (h : KWPole066.Phase066 θ ≠ 1) :
    KWKernel087.S087 N θ
      = (1 - KWPole066.Phase066 θ ^ (N + 1)) / (1 - KWPole066.Phase066 θ) := by
  have hsum : KWKernel087.S087 N θ
      = ∑ k ∈ Finset.range (N + 1), KWPole066.Phase066 θ ^ k := by
    simp only [KWKernel087.S087]
    exact Finset.sum_congr rfl fun k _ => phase_pow087 k θ
  rw [hsum, geom_sum_eq h]
  rw [← neg_sub (KWPole066.Phase066 θ ^ (N + 1)) (1 : ℂ),
    ← neg_sub (KWPole066.Phase066 θ) (1 : ℂ), neg_div_neg_eq]

/-! ### 2. The pointwise geometric bound. -/

/-- pointwise geometric bound away from the identity rotation -/
theorem kernel_geometric_bound087 (N : ℕ) (θ : ℝ) (h : KWPole066.Phase066 θ ≠ 1) :
    KWKernel087.K087 N θ ≤ 4 / (((N : ℝ) + 1) * ‖1 - KWPole066.Phase066 θ‖ ^ 2) := by
  have hne0 : (1 : ℂ) - KWPole066.Phase066 θ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hd : 0 < ‖(1 : ℂ) - KWPole066.Phase066 θ‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm (norm_ne_zero_iff.mpr hne0))
  have hdne : ‖(1 : ℂ) - KWPole066.Phase066 θ‖ ≠ 0 := ne_of_gt hd
  have hS : ‖KWKernel087.S087 N θ‖ ≤ 2 / ‖(1 : ℂ) - KWPole066.Phase066 θ‖ := by
    rw [partial_sum_geom087 N θ h, norm_div]
    have hnum : ‖(1 : ℂ) - KWPole066.Phase066 θ ^ (N + 1)‖ ≤ 2 := by
      have hsub := norm_sub_le (1 : ℂ) (KWPole066.Phase066 θ ^ (N + 1))
      rw [norm_pow, phase_norm087, one_pow, norm_one] at hsub
      linarith
    exact (div_le_div_right hd).mpr hnum
  have hsq : ‖KWKernel087.S087 N θ‖ ^ 2
      ≤ 4 / ‖(1 : ℂ) - KWPole066.Phase066 θ‖ ^ 2 := by
    have hstep : ‖KWKernel087.S087 N θ‖ ^ 2
        ≤ (2 / ‖(1 : ℂ) - KWPole066.Phase066 θ‖) ^ 2 :=
      pow_le_pow_left (norm_nonneg _) hS 2
    have heq : (2 / ‖(1 : ℂ) - KWPole066.Phase066 θ‖) ^ 2
        = 4 / ‖(1 : ℂ) - KWPole066.Phase066 θ‖ ^ 2 := by
      rw [div_pow]; norm_num
    rw [heq] at hstep
    exact hstep
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfin : ((N : ℝ) + 1)⁻¹ * (4 / ‖(1 : ℂ) - KWPole066.Phase066 θ‖ ^ 2)
      = 4 / (((N : ℝ) + 1) * ‖(1 : ℂ) - KWPole066.Phase066 θ‖ ^ 2) := by
    field_simp
  simp only [KWKernel087.K087]
  rw [← hfin]
  exact mul_le_mul_of_nonneg_left hsq (le_of_lt (inv_pos.mpr hNpos))

/-! ### 3. The explicit denominator lower bound. -/

/-- `‖1 - Phase066 θ‖² = 2 - 2 cos θ`. -/
theorem phase_norm_sq087 (θ : ℝ) :
    ‖(1 : ℂ) - KWPole066.Phase066 θ‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [KWPole066.Phase066_eq066, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- explicit positive denominator lower bound on the closed middle interval -/
theorem phase_sub_one_lower087 {δ θ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi)
    (h1 : δ ≤ θ) (h2 : θ ≤ 2 * Real.pi - δ) :
    0 < 2 - 2 * Real.cos δ ∧ 2 - 2 * Real.cos δ ≤ ‖1 - KWPole066.Phase066 θ‖ ^ 2 := by
  have hcos1 : Real.cos δ < 1 := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) hδπ hδ
    rwa [Real.cos_zero] at hlt
  refine ⟨by linarith, ?_⟩
  rw [phase_norm_sq087]
  have hmono : Real.cos θ ≤ Real.cos δ := by
    rcases le_or_lt θ Real.pi with hθ | hθ
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hδ) hθ h1
    · have hb : Real.cos (2 * Real.pi - θ) ≤ Real.cos δ :=
        Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hδ) (by linarith) (by linarith)
      rwa [Real.cos_two_pi_sub] at hb
  linarith

/-! ### 4. Continuity and nonnegativity of the kernel (lane-local). -/

/-- The partial character sum is continuous. -/
theorem continuous_S087B (N : ℕ) : Continuous fun θ : ℝ => KWKernel087.S087 N θ := by
  simp only [KWKernel087.S087]
  refine continuous_finset_sum (Finset.range (N + 1)) fun k _ => ?_
  have hk := KWAction084.continuous_character084 (k : ℤ)
  simpa using hk

/-- The Fejer kernel is continuous. -/
theorem continuous_kernel087B (N : ℕ) : Continuous fun θ : ℝ => KWKernel087.K087 N θ := by
  simp only [KWKernel087.K087]
  exact continuous_const.mul (((continuous_S087B N).norm).pow 2)

/-- The Fejer kernel is nonnegative. -/
theorem kernel_nonneg087B (N : ℕ) (θ : ℝ) : 0 ≤ KWKernel087.K087 N θ := by
  simp only [KWKernel087.K087]
  positivity

/-! ### 5. The tail. -/

/-- the actual normalized tail tends to zero -/
theorem kernel_tail_tendsto087 {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    Filter.Tendsto
      (fun N : ℕ => (2 * Real.pi)⁻¹ * ∫ θ in δ..(2 * Real.pi - δ), KWKernel087.K087 N θ)
      Filter.atTop (nhds 0) := by
  have hab : δ ≤ 2 * Real.pi - δ := by linarith
  obtain ⟨C, hC, hCle⟩ :
      ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ Set.Icc δ (2 * Real.pi - δ),
        C ≤ ‖(1 : ℂ) - KWPole066.Phase066 θ‖ ^ 2 :=
    ⟨2 - 2 * Real.cos δ, (phase_sub_one_lower087 hδ hδπ (le_refl δ) hab).1,
      fun θ hθ => (phase_sub_one_lower087 hδ hδπ hθ.1 hθ.2).2⟩
  have h2piinv : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hbound : ∀ (N : ℕ) (θ : ℝ), θ ∈ Set.Icc δ (2 * Real.pi - δ) →
      KWKernel087.K087 N θ ≤ 4 / (((N : ℝ) + 1) * C) := by
    intro N θ hθ
    have hlow := hCle θ hθ
    have hne : KWPole066.Phase066 θ ≠ 1 := by
      intro hEq
      have h0 : ‖(1 : ℂ) - KWPole066.Phase066 θ‖ ^ 2 = 0 := by rw [hEq]; simp
      rw [h0] at hlow
      linarith
    refine le_trans (kernel_geometric_bound087 N θ hne) ?_
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hNpos hC)
      (mul_le_mul_of_nonneg_left hlow (le_of_lt hNpos))
  have hint : ∀ N : ℕ,
      (∫ θ in δ..(2 * Real.pi - δ), KWKernel087.K087 N θ)
        ≤ (2 * Real.pi - δ - δ) * (4 / (((N : ℝ) + 1) * C)) := by
    intro N
    have h1 : (∫ θ in δ..(2 * Real.pi - δ), KWKernel087.K087 N θ)
        ≤ ∫ _θ in δ..(2 * Real.pi - δ), (4 / (((N : ℝ) + 1) * C)) :=
      intervalIntegral.integral_mono_on hab
        ((continuous_kernel087B N).intervalIntegrable _ _)
        intervalIntegrable_const (fun θ hθ => hbound N θ hθ)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h1
  have hnn : ∀ N : ℕ,
      0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in δ..(2 * Real.pi - δ), KWKernel087.K087 N θ := by
    intro N
    exact mul_nonneg h2piinv
      (intervalIntegral.integral_nonneg hab fun u _ => kernel_nonneg087B N u)
  have hmaj : ∀ N : ℕ,
      (2 * Real.pi)⁻¹ * (∫ θ in δ..(2 * Real.pi - δ), KWKernel087.K087 N θ)
        ≤ ((2 * Real.pi)⁻¹ * ((2 * Real.pi - δ - δ) * (4 / C))) * (1 / ((N : ℝ) + 1)) := by
    intro N
    refine le_trans (mul_le_mul_of_nonneg_left (hint N) h2piinv) (le_of_eq ?_)
    have hkey : (4 : ℝ) / (((N : ℝ) + 1) * C) = (4 / C) * (1 / ((N : ℝ) + 1)) := by
      rw [div_mul_div_comm, mul_one, mul_comm C ((N : ℝ) + 1)]
    rw [hkey]
    ring
  have hg : Filter.Tendsto
      (fun N : ℕ =>
        ((2 * Real.pi)⁻¹ * ((2 * Real.pi - δ - δ) * (4 / C))) * (1 / ((N : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    have ht := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
      ((2 * Real.pi)⁻¹ * ((2 * Real.pi - δ - δ) * (4 / C)))
    simpa using ht
  exact squeeze_zero hnn hmaj hg

end KWKernelTail087

#print axioms KWKernelTail087.partial_sum_geom087
#print axioms KWKernelTail087.kernel_geometric_bound087
#print axioms KWKernelTail087.phase_sub_one_lower087
#print axioms KWKernelTail087.kernel_tail_tendsto087
