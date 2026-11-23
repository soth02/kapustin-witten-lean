import GmOffDiagRadialDenominator160
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
set_option autoImplicit false

namespace GmOffDiagDenominatorSixJet166
open GmOffDiagRadialDenominator160

noncomputable def t (x : ℝ) : ℝ := 1 / (4 * x)
noncomputable def u (x : ℝ) : ℝ := Real.exp (-8 * x)
noncomputable def tc (m : ℕ) : ℝ := (-1 : ℝ)^m * (m.factorial : ℝ) / 4

theorem t_smooth (n : ℕ) (x : ℝ) (hx : x ≠ 0) : ContDiffAt ℝ n t x := by
  exact contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (mul_ne_zero (by norm_num) hx)

theorem u_smooth (n : ℕ) (x : ℝ) : ContDiffAt ℝ n u x := by
  exact (contDiffAt_const.mul contDiffAt_id).exp

theorem d_smooth (n a : ℕ) (x : ℝ) (hx : x ≠ 0) : ContDiffAt ℝ n (d a) x := by
  unfold d
  split_ifs
  · exact (contDiffAt_const.sub (u_smooth n x)).div contDiffAt_const (by norm_num)
  · exact ((contDiffAt_const.sub (t_smooth n x hx)).add
      ((u_smooth n x).mul (contDiffAt_const.add (t_smooth n x hx)))).div
      contDiffAt_const (by norm_num)

theorem tc_succ (m : ℕ) : tc (m+1) = -(tc m * (m+1)) := by
  simp only [tc, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem t_jet_derivative (m : ℕ) (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => tc m * (y⁻¹)^(m+1))
      (tc (m+1) * (x⁻¹)^(m+2)) x := by
  convert ((hasDerivAt_inv hx).pow (m+1)).const_mul (tc m) using 1
  rw [tc_succ]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, inv_pow]
  ring

theorem t_jet (m : ℕ) (x : ℝ) (hx : x ≠ 0) :
    iteratedDeriv m t x = tc m * (x⁻¹)^(m+1) := by
  induction m generalizing x with
  | zero => simp [t, tc, one_div, mul_inv_rev]; ring
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv m t =ᶠ[nhds x] (fun y : ℝ => tc m * (y⁻¹)^(m+1)) := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      exact ih y hy
    rw [he.deriv_eq]
    exact (t_jet_derivative m x hx).deriv

theorem u_jet (m : ℕ) (x : ℝ) : iteratedDeriv m u x = (-8 : ℝ)^m * u x := by
  exact congrFun (iteratedDeriv_exp_const_mul m (-8)) x

theorem exp_moment (m : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    x^m * u x ≤ (m.factorial : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hpow : x^m ≤ (8*x)^m := pow_le_pow_left₀ hx0 (by linarith) m
  have hb := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (8*x) (by linarith : 0 ≤ 8*x) m)
  have hcancel : Real.exp (8*x) * u x = 1 := by
    rw [u, ← Real.exp_add, show 8*x + -8*x = 0 by ring, Real.exp_zero]
  calc
    x^m * u x ≤ ((m.factorial : ℝ) * Real.exp (8*x)) * u x :=
      mul_le_mul_of_nonneg_right (hpow.trans (by nlinarith [hb])) (Real.exp_pos _).le
    _ = (m.factorial : ℝ) := by rw [mul_assoc, hcancel, mul_one]

theorem abs_t_jet (m : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    |iteratedDeriv m t x| = (m.factorial : ℝ) / 4 * (x⁻¹)^(m+1) := by
  have hx0 : 0 < x := by linarith
  rw [t_jet m x (by linarith), tc]
  simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    Nat.abs_cast, abs_of_pos (inv_pos.mpr hx0), abs_of_pos (by norm_num : (0:ℝ)<4)]
  ring

theorem t_jet_bound (m : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    |iteratedDeriv m t x| ≤ (m.factorial : ℝ)/4 := by
  rw [abs_t_jet m x hx]
  have hi : 0 ≤ x⁻¹ := by positivity
  have hi1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hi hi1)

theorem t_weighted (m : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    x^m * |iteratedDeriv m t x| ≤ (m.factorial : ℝ)/4 := by
  rw [abs_t_jet m x hx]
  have hcancel : x^m * (x⁻¹)^m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by linarith : x ≠ 0), one_pow]
  calc
    x^m * ((m.factorial : ℝ)/4 * (x⁻¹)^(m+1)) =
      ((m.factorial : ℝ)/4 * x⁻¹) * (x^m * (x⁻¹)^m) := by rw [pow_succ]; ring
    _ = (m.factorial : ℝ)/4 * x⁻¹ := by rw [hcancel, mul_one]
    _ ≤ (m.factorial : ℝ)/4 := mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hx)

theorem abs_u_jet (m : ℕ) (x : ℝ) :
    |iteratedDeriv m u x| = (8 : ℝ)^m * u x := by
  rw [u_jet, abs_mul, abs_pow]
  simp only [abs_neg, abs_of_pos (by norm_num : (0:ℝ)<8), u, abs_of_pos (Real.exp_pos _)]

theorem u_weighted (m : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    x^m * |iteratedDeriv m u x| ≤ (8 : ℝ)^m * (m.factorial : ℝ) := by
  rw [abs_u_jet]
  nlinarith [mul_le_mul_of_nonneg_left (exp_moment m x hx) (by positivity : 0 ≤ (8:ℝ)^m)]

noncomputable def pc (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * ((i.factorial : ℝ)/4) * (8:ℝ)^(m-i)

theorem pc_nonneg (m : ℕ) : 0 ≤ pc m := by
  unfold pc
  exact Finset.sum_nonneg (fun i hi => by positivity)

theorem tu_weighted (m : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    x^m * |iteratedDeriv m (fun y => t y * u y) x| ≤ pc m * (m.factorial : ℝ) := by
  have hx0 : x ≠ 0 := by linarith
  have hs : UniqueDiffOn ℝ (Set.Ioi (0:ℝ)) := isOpen_Ioi.uniqueDiffOn
  have ht : ContDiffOn ℝ m t (Set.Ioi (0:ℝ)) :=
    fun y hy => (t_smooth m y (ne_of_gt hy)).contDiffWithinAt
  have hu : ContDiffOn ℝ m u (Set.Ioi (0:ℝ)) :=
    fun y hy => (u_smooth m y).contDiffWithinAt
  have hxm : x ∈ Set.Ioi (0:ℝ) := by change 0 < x; linarith
  have hb := norm_iteratedFDerivWithin_mul_le ht hu hs hxm (n := m) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs
    ((t_smooth m x hx0).mul (u_smooth m x)) hxm,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hb
  have het (r : ℕ) : ‖iteratedFDerivWithin ℝ r t (Set.Ioi (0:ℝ)) x‖ =
      |iteratedDeriv r t x| := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (t_smooth r x hx0) hxm,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have heu (r : ℕ) : ‖iteratedFDerivWithin ℝ r u (Set.Ioi (0:ℝ)) x‖ =
      |iteratedDeriv r u x| := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (u_smooth r x) hxm,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  simp only [het, heu, abs_u_jet] at hb
  have hb' : |iteratedDeriv m (fun y => t y * u y) x| ≤ pc m * u x := by
    apply hb.trans
    rw [pc, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hc : 0 ≤ (m.choose i : ℝ) := by positivity
    have he : 0 ≤ (8:ℝ)^(m-i) * u x := by unfold u; positivity
    calc
      (m.choose i : ℝ) * |iteratedDeriv i t x| * ((8:ℝ)^(m-i) * u x) ≤
          (m.choose i : ℝ) * ((i.factorial : ℝ)/4) * ((8:ℝ)^(m-i) * u x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (t_jet_bound i x hx) hc) he
      _ = _ := by ring
  calc
    x^m * |iteratedDeriv m (fun y => t y * u y) x| ≤ x^m * (pc m * u x) :=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = pc m * (x^m * u x) := by ring
    _ ≤ pc m * (m.factorial : ℝ) := mul_le_mul_of_nonneg_left (exp_moment m x hx) (pc_nonneg m)

theorem d_one_jet (m : ℕ) (hm : 0 < m) (x : ℝ) :
    iteratedDeriv m (d 1) x = -(1/2 : ℝ) * iteratedDeriv m u x := by
  have heq : d 1 = fun y => (1/2 : ℝ) + (-(1/2 : ℝ) * u y) := by
    funext y; rw [d_one]; unfold u; ring
  rw [heq, iteratedDeriv_const_add hm, iteratedDeriv_const_mul (u_smooth m x)]

theorem d_two_jet (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : x ≠ 0) :
    iteratedDeriv m (d 2) x = (1/2 : ℝ) *
      (-iteratedDeriv m t x + (iteratedDeriv m u x +
        iteratedDeriv m (fun y => t y * u y) x)) := by
  have heq : d 2 = fun y => (1/2 : ℝ) *
      (1 + (-t y + (u y + t y * u y))) := by
    funext y; rw [d_two]; unfold t u; ring
  have ht := t_smooth m x hx
  have hu := u_smooth m x
  have htu := ht.mul hu
  rw [heq, iteratedDeriv_const_mul (contDiffAt_const.add (ht.neg.add (hu.add htu))),
    iteratedDeriv_const_add hm]
  rw [show (fun y => -t y + (u y + t y * u y)) =
    (-t) + (u + (fun y => t y * u y)) from rfl,
    iteratedDeriv_add (f := -t) (g := u + (fun y => t y * u y)) ht.neg (hu.add htu),
    iteratedDeriv_add (f := u) (g := fun y => t y * u y) hu htu]
  rw [show iteratedDeriv m (-t) x = -iteratedDeriv m t x from iteratedDeriv_neg m t x]

noncomputable def bc (m : ℕ) : ℝ :=
  1 + (m.factorial : ℝ)/4 + (8:ℝ)^m * (m.factorial : ℝ) + pc m * (m.factorial : ℝ)

theorem bc_pos (m : ℕ) : 0 < bc m := by
  have := pc_nonneg m
  unfold bc
  positivity

theorem d_weighted (a m : ℕ) (ha : a = 1 ∨ a = 2) (x : ℝ) (hx : 1 ≤ x) :
    x^m * |iteratedDeriv m (d a) x| ≤ bc m := by
  by_cases hm : m = 0
  · subst m
    simp only [iteratedDeriv_zero, pow_zero, one_mul]
    rcases ha with rfl | rfl
    · have h := column_one x hx
      rw [abs_of_nonneg (by linarith [h.2.1] : 0 ≤ d 1 x)]
      exact h.2.2.1.trans (by unfold bc; have := pc_nonneg 0; norm_num; linarith)
    · have h := column_two x hx
      rw [abs_of_nonneg (by linarith [h.2.1] : 0 ≤ d 2 x)]
      exact h.2.2.1.trans (by unfold bc; have := pc_nonneg 0; norm_num; linarith)
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  have ht := t_weighted m x hx
  have hu := u_weighted m x hx
  have hp := tu_weighted m x hx
  have hxpow : 0 ≤ x^m := by positivity
  have hA : 0 ≤ (m.factorial : ℝ)/4 := by positivity
  have hB : 0 ≤ (8:ℝ)^m * (m.factorial : ℝ) := by positivity
  have hP : 0 ≤ pc m * (m.factorial : ℝ) :=
    mul_nonneg (pc_nonneg m) (by positivity)
  rcases ha with rfl | rfl
  · rw [d_one_jet m hm0, abs_mul]
    norm_num only [abs_neg, abs_div, abs_one, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hb := mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1/2)
    unfold bc
    have hpc := pc_nonneg m
    nlinarith only [hb, hA, hB, hP]
  · rw [d_two_jet m hm0 x (by linarith), abs_mul]
    norm_num only [abs_div, abs_one, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hab : |-iteratedDeriv m t x + (iteratedDeriv m u x +
        iteratedDeriv m (fun y => t y * u y) x)| ≤
        |iteratedDeriv m t x| + (|iteratedDeriv m u x| +
          |iteratedDeriv m (fun y => t y * u y) x|) := by
      calc
        _ ≤ |-iteratedDeriv m t x| + |iteratedDeriv m u x +
          iteratedDeriv m (fun y => t y * u y) x| := abs_add _ _
        _ ≤ _ := by rw [abs_neg]; gcongr; exact abs_add _ _
    have hb := mul_le_mul_of_nonneg_left hab hxpow
    unfold bc
    have hpc := pc_nonneg m
    nlinarith only [ht, hu, hp, hb, hA, hB, hP]

theorem normalized_denominator_sixjet166 :
    ∃ C : ℝ, 0 < C ∧
      ∀ a : ℕ, (a = 1 ∨ a = 2) →
        (∀ l : ℝ, 1 ≤ l →
          ContDiffAt ℝ 6 (GmOffDiagRadialDenominator160.d a) l) ∧
        ∀ m : ℕ, m ≤ 6 → ∀ l : ℝ, 1 ≤ l →
          |iteratedDeriv m (GmOffDiagRadialDenominator160.d a) l| ≤ C / l ^ m := by
  let C : ℝ := ∑ m ∈ Finset.range 7, bc m
  have hC : 0 < C := by
    apply Finset.sum_pos
    · intro i hi; exact bc_pos i
    · exact ⟨0, by simp⟩
  refine ⟨C, hC, ?_⟩
  intro a ha
  refine ⟨fun l hl => d_smooth 6 a l (by linarith), ?_⟩
  intro m hm l hl
  have hmC : bc m ≤ C := by
    apply Finset.single_le_sum (fun i hi => (bc_pos i).le)
    exact Finset.mem_range.mpr (by omega)
  apply (le_div_iff₀ (by positivity : 0 < l^m)).mpr
  simpa only [mul_comm] using (d_weighted a m ha l hl).trans hmC

end GmOffDiagDenominatorSixJet166
