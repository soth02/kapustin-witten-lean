import First283
/-! Job 305 first test: the single-seam, height-fixed case of G1.
`cell_ext`: a cell-local Hoelder bound (open cell `A`, strict distance window `ρ`) extends to the closed
cell (accepted `closure_le_pairs`). `seam_legs`: two closed cells sharing a seam point `m` with both legs
no longer than `dist p q` give the constant `2C` (accepted `two_leg`). `g1_single_seam`: on `Fin 4 → ℝ`
(sup metric), one tangential coordinate `i` crosses the seam value `s`, the height is fixed (`p 3 = q 3`),
and the seam point is `Function.update p i s`. -/
noncomputable section
open Set Filter Topology

namespace KWG1305

theorem cell_ext {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] {f : X → E} {A : Set X}
    {C γ ρ : ℝ} (hγ : 0 < γ) (hf : ContinuousOn f (closure A))
    (hloc : ∀ p ∈ A, ∀ q ∈ A, dist p q < ρ → ‖f p - f q‖ ≤ C * dist p q ^ γ) :
    ∀ p ∈ closure A, ∀ q ∈ closure A, dist p q < ρ → ‖f p - f q‖ ≤ C * dist p q ^ γ := by
  intro p hp q hq hpq
  have hW : IsOpen {z : X × X | dist z.1 z.2 < ρ} := by
    refine isOpen_lt ?_ continuous_const
    fun_prop
  have hΦ : ContinuousOn (fun z : X × X => ‖f z.1 - f z.2‖) (closure A ×ˢ closure A) :=
    ((hf.comp continuousOn_fst (fun z hz => hz.1)).sub
      (hf.comp continuousOn_snd (fun z hz => hz.2))).norm
  have hΨ : ContinuousOn (fun z : X × X => C * dist z.1 z.2 ^ γ) (closure A ×ˢ closure A) := by
    refine Continuous.continuousOn ?_
    exact continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const (fun _ => Or.inr hγ.le))
  exact KWHoelder283.closure_le_pairs hW hΦ hΨ (fun z hz => hloc z.1 hz.1.1 z.2 hz.1.2 hz.2)
    (p, q) ⟨⟨hp, hq⟩, hpq⟩

theorem seam_legs {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] {f : X → E} {C γ : ℝ}
    (hγ : 0 ≤ γ) (hC : 0 ≤ C) {p q m : X}
    (h1 : ‖f p - f m‖ ≤ C * dist p m ^ γ) (h2 : ‖f m - f q‖ ≤ C * dist m q ^ γ)
    (d1 : dist p m ≤ dist p q) (d2 : dist m q ≤ dist p q) :
    ‖f p - f q‖ ≤ 2 * C * dist p q ^ γ := by
  set g : ℝ → E := fun t => if t = 0 then f p else if t = 1 then f m else f q with hg
  have g0 : g 0 = f p := by simp [hg]
  have g1 : g 1 = f m := by simp [hg]
  have g2 : g 2 = f q := by norm_num [hg]
  have e1 : dist p m ^ γ ≤ dist p q ^ γ := Real.rpow_le_rpow dist_nonneg d1 hγ
  have e2 : dist m q ^ γ ≤ dist p q ^ γ := Real.rpow_le_rpow dist_nonneg d2 hγ
  have hC' : 0 ≤ C * dist p q ^ γ := mul_nonneg hC (Real.rpow_nonneg dist_nonneg _)
  have k := KWHoelder283.two_leg (g := g) (x := 0) (y := 2) (m := 1) (C := C * dist p q ^ γ) (d := 1)
    hγ hC' (by norm_num) (by norm_num)
    (by rw [g0, g1]; norm_num; exact h1.trans (mul_le_mul_of_nonneg_left e1 hC))
    (by rw [g1, g2]; norm_num; exact h2.trans (mul_le_mul_of_nonneg_left e2 hC))
  rw [g0, g2] at k
  simpa [mul_assoc] using k

/-- FIRST TEST (single seam, height fixed). -/
theorem g1_single_seam {E : Type*} [NormedAddCommGroup E] {f : (Fin 4 → ℝ) → E} {A B : Set (Fin 4 → ℝ)}
    {C γ ρ : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C)
    (hfA : ContinuousOn f (closure A)) (hfB : ContinuousOn f (closure B))
    (hA : ∀ p ∈ A, ∀ q ∈ A, dist p q < ρ → ‖f p - f q‖ ≤ C * dist p q ^ γ)
    (hB : ∀ p ∈ B, ∀ q ∈ B, dist p q < ρ → ‖f p - f q‖ ≤ C * dist p q ^ γ)
    {p q : Fin 4 → ℝ} {i : Fin 4} {s : ℝ} (hp : p ∈ closure A) (hq : q ∈ closure B)
    (hmA : Function.update p i s ∈ closure A) (hmB : Function.update p i s ∈ closure B)
    (h3 : p 3 = q 3) (hs : (p i ≤ s ∧ s ≤ q i) ∨ (q i ≤ s ∧ s ≤ p i)) (hpq : dist p q < ρ) :
    ‖f p - f q‖ ≤ 2 * C * dist p q ^ γ := by
  have _h3 := h3
  set m := Function.update p i s
  have hi : |p i - q i| ≤ dist p q := by
    have := dist_le_pi_dist p q i; rwa [Real.dist_eq] at this
  have d1 : dist p m ≤ dist p q := by
    refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
    rw [Real.dist_eq]
    by_cases hj : j = i
    · subst hj; simp only [m, Function.update_self]
      refine le_trans ?_ hi; rw [abs_le]; rw [abs_le] at *
      rcases hs with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith [abs_nonneg (p j - q j),
        le_abs_self (p j - q j), neg_abs_le (p j - q j)]
    · simp only [m, Function.update_of_ne hj, sub_self, abs_zero]; exact dist_nonneg
  have d2 : dist m q ≤ dist p q := by
    refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
    rw [Real.dist_eq]
    by_cases hj : j = i
    · subst hj; simp only [m, Function.update_self]
      refine le_trans ?_ hi
      rcases hs with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · simp only [m, Function.update_of_ne hj]
      have := dist_le_pi_dist p q j; rwa [Real.dist_eq] at this
  exact seam_legs hγ.le hC
    (cell_ext hγ hfA hA p hp m hmA (lt_of_le_of_lt d1 hpq))
    (cell_ext hγ hfB hB m hmB q hq (lt_of_le_of_lt d2 hpq)) d1 d2

end KWG1305
