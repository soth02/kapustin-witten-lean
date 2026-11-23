import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
namespace GmDifferenceTower223
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem difference_bound223
    (F : ℕ → ℝ → E) (k : ℕ) (x h M : ℝ)
    (hh : 0 < h) (hM : 0 ≤ M)
    (hderiv : ∀ r : ℕ, r < k → ∀ t : ℝ,
      t ∈ Set.Icc x (x + (k : ℝ) * h) →
      HasDerivAt (F r) (F (r + 1) t) t)
    (hbound : ∀ t : ℝ, t ∈ Set.Icc x (x + (k : ℝ) * h) →
      ‖F k t‖ ≤ M) :
    ‖Nat.iterate
        (fun g : ℝ → E => fun t : ℝ => g (t + h) - g t)
        k (F 0) x‖ ≤ h ^ k * M := by
  induction k generalizing F x M with
  | zero =>
      simpa using hbound x (by simp)
  | succ k ih =>
      have hk : (0 : ℝ) ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh.le
      have cast_succ : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by simp
      have mem_left (t : ℝ) (ht : t ∈ Set.Icc x (x + (k : ℝ) * h)) :
          t ∈ Set.Icc x (x + ((k + 1 : ℕ) : ℝ) * h) := by
        constructor
        · exact ht.1
        · rw [cast_succ]; nlinarith [ht.2]
      have mem_shift (t : ℝ) (ht : t ∈ Set.Icc x (x + (k : ℝ) * h)) :
          t + h ∈ Set.Icc x (x + ((k + 1 : ℕ) : ℝ) * h) := by
        rw [cast_succ]
        constructor <;> nlinarith [ht.1, ht.2]
      let G : ℕ → ℝ → E := fun r t => F r (t + h) - F r t
      have gd : ∀ r : ℕ, r < k → ∀ t : ℝ,
          t ∈ Set.Icc x (x + (k : ℝ) * h) → HasDerivAt (G r) (G (r + 1) t) t := by
        intro r hr t ht
        have hd : HasDerivAt (fun t => F r (t + h)) (F (r + 1) (t + h)) t := by
          simpa only [Function.comp_def, one_smul] using
            (hderiv r (by omega) (t + h) (mem_shift t ht)).scomp t
              ((hasDerivAt_id t).add_const h)
        exact hd.sub (hderiv r (by omega) t (mem_left t ht))
      have gb : ∀ t : ℝ, t ∈ Set.Icc x (x + (k : ℝ) * h) → ‖G k t‖ ≤ h * M := by
        intro t ht
        have seg (u : ℝ) (hu : u ∈ Set.Icc t (t + h)) :
            u ∈ Set.Icc x (x + ((k + 1 : ℕ) : ℝ) * h) :=
          ⟨le_trans ht.1 hu.1, le_trans hu.2 (mem_shift t ht).2⟩
        have mv := norm_image_sub_le_of_norm_deriv_le_segment'
          (fun u hu => (hderiv k (by omega) u (seg u hu)).hasDerivWithinAt)
          (fun u hu => hbound u (seg u ⟨hu.1, hu.2.le⟩))
          (t + h) (show t + h ∈ Set.Icc t (t + h) from ⟨by linarith, le_rfl⟩)
        simpa [G, mul_comm] using mv
      have result := ih G x (h * M) (mul_nonneg hh.le hM) gd gb
      simpa only [Function.iterate_succ_apply, G, pow_succ, mul_assoc] using result
end GmDifferenceTower223
