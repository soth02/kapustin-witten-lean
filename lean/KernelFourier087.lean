/-
Packet 087, lane A -- the elementary properties of the frozen Fejer kernel
`KWKernel087.K087` and its finite Fourier expansion in the triangular weights
`KWKernel087.a087`.

Nothing here redefines the frozen data module `KernelData087`.  The route is:

  * `conj (Phase066 x) = Phase066 (-x)` (Mathlib `Complex.exp_conj`);
  * `(‖z‖^2 : ℂ) = z * conj z` (`Complex.sq_norm` + `Complex.mul_conj`);
  * expand `S087 N θ * conj (S087 N θ)` as a sum over the square index set
    `range (N+1) ×ˢ range (N+1)` whose `(i,j)` term is `Phase066 (-(j-i)·θ)`;
  * group the square fiberwise over `m = q.2 - q.1 ∈ Icc (-N) N`
    (`Finset.sum_fiberwise_of_maps_to`), the fibre over `m` having exactly
    `N + 1 - |m|` elements (`card_diff087`, by `Finset.card_nbij'`);
  * divide by `N+1`.

No `sorry`, no new axiom, no `private`, no blanket `Mathlib` import.
-/
import KernelData087

set_option autoImplicit false

noncomputable section

namespace KWKernelFourier087

/-! ### 0. Phase helpers. -/

/-- The conjugate of the frozen scalar phase is the phase at the negated angle. -/
theorem conj_phase087 (x : ℝ) :
    (starRingEnd ℂ) (KWPole066.Phase066 x) = KWPole066.Phase066 (-x) := by
  simp only [KWPole066.Phase066]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

/-- The frozen phase is trivial at every natural multiple of `2π`. -/
theorem phase_nat_two_pi087 (k : ℕ) :
    KWPole066.Phase066 ((k : ℝ) * (2 * Real.pi)) = 1 := by
  simp only [KWPole066.Phase066]
  have h : (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I
      = ((k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-! ### 1. Nonnegativity. -/

theorem kernel_nonneg087 (N : ℕ) (θ : ℝ) : 0 ≤ KWKernel087.K087 N θ := by
  have hrw : KWKernel087.K087 N θ = ((N : ℝ) + 1)⁻¹ * ‖KWKernel087.S087 N θ‖ ^ 2 := rfl
  rw [hrw]
  have h0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  exact mul_nonneg (inv_nonneg.mpr (by linarith)) (sq_nonneg _)

/-! ### 2. Continuity. -/

theorem continuous_sum087 (N : ℕ) : Continuous (KWKernel087.S087 N) := by
  have hrw : (KWKernel087.S087 N)
      = fun θ : ℝ => ∑ k ∈ Finset.range (N + 1), KWPole066.Phase066 ((k : ℝ) * θ) := rfl
  rw [hrw]
  refine continuous_finset_sum _ ?_
  intro k _
  have h := KWAction084.continuous_character084 (k : ℤ)
  simpa using h

theorem continuous_kernel087 (N : ℕ) : Continuous (KWKernel087.K087 N) := by
  have hrw : (KWKernel087.K087 N)
      = fun θ : ℝ => ((N : ℝ) + 1)⁻¹ * ‖KWKernel087.S087 N θ‖ ^ 2 := rfl
  rw [hrw]
  exact continuous_const.mul (((continuous_sum087 N).norm).pow 2)

/-! ### 3. Periodicity. -/

theorem sum_periodic087 (N : ℕ) (θ : ℝ) :
    KWKernel087.S087 N (θ + 2 * Real.pi) = KWKernel087.S087 N θ := by
  have hL : KWKernel087.S087 N (θ + 2 * Real.pi)
      = ∑ k ∈ Finset.range (N + 1), KWPole066.Phase066 ((k : ℝ) * (θ + 2 * Real.pi)) := rfl
  have hR : KWKernel087.S087 N θ
      = ∑ k ∈ Finset.range (N + 1), KWPole066.Phase066 ((k : ℝ) * θ) := rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hsplit : (k : ℝ) * (θ + 2 * Real.pi) = (k : ℝ) * θ + (k : ℝ) * (2 * Real.pi) := by ring
  rw [hsplit, KWProjectionAction081.phase_add081, phase_nat_two_pi087, mul_one]

theorem kernel_periodic087 (N : ℕ) (θ : ℝ) :
    KWKernel087.K087 N (θ + 2 * Real.pi) = KWKernel087.K087 N θ := by
  have hL : KWKernel087.K087 N (θ + 2 * Real.pi)
      = ((N : ℝ) + 1)⁻¹ * ‖KWKernel087.S087 N (θ + 2 * Real.pi)‖ ^ 2 := rfl
  have hR : KWKernel087.K087 N θ
      = ((N : ℝ) + 1)⁻¹ * ‖KWKernel087.S087 N θ‖ ^ 2 := rfl
  rw [hL, hR, sum_periodic087]

/-! ### 4. The counting identity for differences of indices. -/

/-- the counting identity for DIFFERENCES of indices -/
theorem card_diff087 (N : ℕ) (m : ℤ) (hm : m ∈ Finset.Icc (-(N:ℤ)) (N:ℤ)) :
    (((Finset.range (N+1) ×ˢ Finset.range (N+1)).filter
        (fun q => (q.2 : ℤ) - (q.1 : ℤ) = m)).card : ℝ)
      = ((N : ℝ) + 1) - |(m : ℝ)| := by
  rw [Finset.mem_Icc] at hm
  have habs : m.natAbs ≤ N := by omega
  have hcard : ((Finset.range (N+1) ×ˢ Finset.range (N+1)).filter
      (fun q => (q.2 : ℤ) - (q.1 : ℤ) = m)).card = N + 1 - m.natAbs := by
    rw [← Finset.card_range (N + 1 - m.natAbs)]
    rcases le_or_lt 0 m with hsign | hsign
    · refine Finset.card_nbij' (fun q => q.1) (fun n => (n, n + m.natAbs)) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        simp only [Finset.mem_range]
        omega
      · intro n hn
        simp only [Finset.mem_range] at hn
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · show n ∈ Finset.range (N + 1)
          exact Finset.mem_range.mpr (by omega)
        · show n + m.natAbs ∈ Finset.range (N + 1)
          exact Finset.mem_range.mpr (by omega)
        · show ((n + m.natAbs : ℕ) : ℤ) - ((n : ℕ) : ℤ) = m
          omega
      · rintro ⟨q1, q2⟩ hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        have hq2 : q1 + m.natAbs = q2 := by omega
        show (q1, q1 + m.natAbs) = (q1, q2)
        rw [hq2]
      · intro n _
        rfl
    · refine Finset.card_nbij' (fun q => q.2) (fun n => (n + m.natAbs, n)) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        simp only [Finset.mem_range]
        omega
      · intro n hn
        simp only [Finset.mem_range] at hn
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · show n + m.natAbs ∈ Finset.range (N + 1)
          exact Finset.mem_range.mpr (by omega)
        · show n ∈ Finset.range (N + 1)
          exact Finset.mem_range.mpr (by omega)
        · show ((n : ℕ) : ℤ) - ((n + m.natAbs : ℕ) : ℤ) = m
          omega
      · rintro ⟨q1, q2⟩ hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        have hq1 : q2 + m.natAbs = q1 := by omega
        show (q2 + m.natAbs, q2) = (q1, q2)
        rw [hq1]
      · intro n _
        rfl
  have hle : m.natAbs ≤ N + 1 := le_trans habs (Nat.le_succ N)
  have hnat : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by
    rw [show ((m.natAbs : ℕ) : ℝ) = (((m.natAbs : ℕ) : ℤ) : ℝ) from (Int.cast_natCast _).symm]
    rcases le_or_lt 0 m with hs | hs
    · rw [show ((m.natAbs : ℕ) : ℤ) = m from by omega,
        abs_of_nonneg (show (0:ℝ) ≤ (m : ℝ) by exact_mod_cast hs)]
    · rw [show ((m.natAbs : ℕ) : ℤ) = -m from by omega,
        abs_of_neg (show ((m : ℝ)) < 0 by exact_mod_cast hs)]
      push_cast
      ring
  have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [hcard, Nat.cast_sub hle, hnat, hcast]

/-! ### 5. The finite Fourier expansion. -/

theorem kernel_fourier087 (N : ℕ) (θ : ℝ) :
    ((KWKernel087.K087 N θ : ℝ) : ℂ)
      = ∑ m ∈ Finset.Icc (-(N:ℤ)) (N:ℤ),
          ((KWKernel087.a087 N m : ℝ) : ℂ) * KWPole066.Phase066 (-(m : ℝ) * θ) := by
  have hSdef : KWKernel087.S087 N θ
      = ∑ k ∈ Finset.range (N + 1), KWPole066.Phase066 ((k : ℝ) * θ) := rfl
  have hconj : (starRingEnd ℂ) (KWKernel087.S087 N θ)
      = ∑ j ∈ Finset.range (N + 1), KWPole066.Phase066 (-((j : ℝ) * θ)) := by
    rw [hSdef, map_sum]
    exact Finset.sum_congr rfl (fun k _ => conj_phase087 _)
  have hsq : ((‖KWKernel087.S087 N θ‖ ^ 2 : ℝ) : ℂ)
      = KWKernel087.S087 N θ * (starRingEnd ℂ) (KWKernel087.S087 N θ) := by
    rw [Complex.sq_norm]
    exact (Complex.mul_conj _).symm
  have hprod : KWKernel087.S087 N θ * (starRingEnd ℂ) (KWKernel087.S087 N θ)
      = ∑ q ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
          KWPole066.Phase066 (-(((q.2 : ℤ) - (q.1 : ℤ) : ℤ) : ℝ) * θ) := by
    rw [hconj, hSdef, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    dsimp only
    rw [← KWProjectionAction081.phase_add081]
    congr 1
    push_cast
    ring
  have hmaps : ∀ q ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
      ((q.2 : ℤ) - (q.1 : ℤ)) ∈ Finset.Icc (-(N:ℤ)) (N:ℤ) := by
    intro q hq
    simp only [Finset.mem_product, Finset.mem_range] at hq
    rw [Finset.mem_Icc]
    omega
  have hfib := Finset.sum_fiberwise_of_maps_to
      (g := fun q : ℕ × ℕ => (q.2 : ℤ) - (q.1 : ℤ)) hmaps
      (fun q : ℕ × ℕ => KWPole066.Phase066 (-(((q.2 : ℤ) - (q.1 : ℤ) : ℤ) : ℝ) * θ))
  simp only [] at hfib
  have hfibre : ∀ m ∈ Finset.Icc (-(N:ℤ)) (N:ℤ),
      (∑ q ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun q => (q.2 : ℤ) - (q.1 : ℤ) = m),
            KWPole066.Phase066 (-(((q.2 : ℤ) - (q.1 : ℤ) : ℤ) : ℝ) * θ))
      = ((((N : ℝ) + 1 - |(m : ℝ)|) : ℝ) : ℂ) * KWPole066.Phase066 (-(m : ℝ) * θ) := by
    intro m hm
    have hconst : ∀ q ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun q => (q.2 : ℤ) - (q.1 : ℤ) = m),
          KWPole066.Phase066 (-(((q.2 : ℤ) - (q.1 : ℤ) : ℤ) : ℝ) * θ)
          = KWPole066.Phase066 (-(m : ℝ) * θ) := by
      intro q hq
      rw [(Finset.mem_filter.mp hq).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [← card_diff087 N m hm]
    push_cast
    ring
  have harith : ∀ m : ℤ,
      ((N : ℝ) + 1)⁻¹ * (((N : ℝ) + 1) - |(m : ℝ)|) = KWKernel087.a087 N m := by
    intro m
    have h0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hc : ((N : ℝ) + 1) ≠ 0 := by intro hcon; linarith
    simp only [KWKernel087.a087]
    rw [mul_sub, inv_mul_cancel₀ hc, div_eq_inv_mul]
  have hK : ((KWKernel087.K087 N θ : ℝ) : ℂ)
      = ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ)
          * (KWKernel087.S087 N θ * (starRingEnd ℂ) (KWKernel087.S087 N θ)) := by
    have hrw : KWKernel087.K087 N θ = ((N : ℝ) + 1)⁻¹ * ‖KWKernel087.S087 N θ‖ ^ 2 := rfl
    rw [hrw, Complex.ofReal_mul, hsq]
  rw [hK, hprod, ← hfib, Finset.sum_congr rfl hfibre, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [← mul_assoc, ← Complex.ofReal_mul, harith m]

/-! ### 6. PI-003 low-order discriminating evaluations. -/

theorem kernel_zero087 (θ : ℝ) : KWKernel087.K087 0 θ = 1 := by
  have hS : KWKernel087.S087 0 θ = 1 := by
    have h : KWKernel087.S087 0 θ
        = ∑ k ∈ Finset.range 1, KWPole066.Phase066 ((k : ℝ) * θ) := rfl
    rw [h, Finset.sum_range_one]
    simp only [Nat.cast_zero, zero_mul, KWProjectionAction081.phase_zero081]
  have hrw : KWKernel087.K087 0 θ
      = (((0 : ℕ) : ℝ) + 1)⁻¹ * ‖KWKernel087.S087 0 θ‖ ^ 2 := rfl
  rw [hrw, hS]
  norm_num

theorem kernel_one087 (θ : ℝ) : KWKernel087.K087 1 θ = 1 + Real.cos θ := by
  have hS : KWKernel087.S087 1 θ = 1 + KWPole066.Phase066 θ := by
    have h : KWKernel087.S087 1 θ
        = ∑ k ∈ Finset.range 2, KWPole066.Phase066 ((k : ℝ) * θ) := rfl
    rw [h, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul,
      KWProjectionAction081.phase_zero081]
  have hre : (KWKernel087.S087 1 θ).re = 1 + Real.cos θ := by
    rw [hS, KWPole066.Phase066_eq066]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : (KWKernel087.S087 1 θ).im = Real.sin θ := by
    rw [hS, KWPole066.Phase066_eq066]
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hrw : KWKernel087.K087 1 θ
      = (((1 : ℕ) : ℝ) + 1)⁻¹ * ‖KWKernel087.S087 1 θ‖ ^ 2 := rfl
  have h2 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  have key : (1 + Real.cos θ) * (1 + Real.cos θ) + Real.sin θ * Real.sin θ
      = 2 * (1 + Real.cos θ) := by nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hrw, Complex.sq_norm, Complex.normSq_apply, hre, him, h2, key]
  ring

end KWKernelFourier087

end

#print axioms KWKernelFourier087.kernel_nonneg087
#print axioms KWKernelFourier087.continuous_kernel087
#print axioms KWKernelFourier087.kernel_periodic087
#print axioms KWKernelFourier087.card_diff087
#print axioms KWKernelFourier087.kernel_fourier087
#print axioms KWKernelFourier087.kernel_zero087
#print axioms KWKernelFourier087.kernel_one087
