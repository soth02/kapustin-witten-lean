import GmConjFourier266
import GmConjDiff266
open scoped BigOperators
open GmOffDiagOverlap159
set_option autoImplicit false
namespace GmRealG266
theorem real_G266 (a : ℝ × ℝ → (Fin 3 → ℤ) → Matrix (Fin 24) (Fin 24) ℂ)
    (hconj : ∀ (p : ℝ × ℝ) (n : Fin 3 → ℤ), (a p (-n)).map (starRingEnd ℂ) = a p n) :
    let Q : Fin 3 → ℝ × ℝ → (Fin 3 → ℝ) → Matrix (Fin 24) (Fin 24) ℂ := fun k p r =>
      (dj k r ^ 6)⁻¹ • F216 (Nat.iterate (diff k) 6 (a p)) r
    let G : (ℝ × ℝ) × (Fin 3 → ℝ) → Matrix (Fin 24) (Fin 24) ℂ := fun q =>
      if dj 0 q.2 ≠ 0 then Q 0 q.1 q.2
      else if dj 1 q.2 ≠ 0 then Q 1 q.1 q.2
      else if dj 2 q.2 ≠ 0 then Q 2 q.1 q.2
      else F216 (a q.1) q.2
    ∀ (p : ℝ × ℝ) (r : Fin 3 → ℝ),
      (G (p, r)).map (starRingEnd ℂ) = G (p, r) ∧ (G (p, r)).map Complex.im = 0 := by
  classical
  intro Q G p r
  have hfun : (fun n => (a p (-n)).map (starRingEnd ℂ)) = a p := funext (hconj p)
  have hfall : (F216 (a p) r).map (starRingEnd ℂ) = F216 (a p) r := by
    rw [GmConjFourier266.conj_F216_266, hfun]
  have hQ (k : Fin 3) : (Q k p r).map (starRingEnd ℂ) = Q k p r := by
    have hdiff : (fun n => (Nat.iterate (diff k) 6 (a p) (-n)).map (starRingEnd ℂ)) =
        (fun n => Nat.iterate (diff k) 6 (a p) (n - (6 : ℤ) • ej k)) := by
      funext n
      rw [GmConjDiff266.conj_diff_iter266, hfun]
    change GmConjFourier266.sigma ((dj k r ^ 6)⁻¹ • F216 (Nat.iterate (diff k) 6 (a p)) r) = _
    rw [GmConjFourier266.sigma_smul]
    change (starRingEnd ℂ) ((dj k r ^ 6)⁻¹) •
      (F216 (Nat.iterate (diff k) 6 (a p)) r).map (starRingEnd ℂ) = _
    rw [map_inv₀, GmConjDiff266.conj_dj_pow266,
      GmConjFourier266.conj_F216_266, hdiff, GmConjFourier266.F216_shift_six266,
      smul_smul, mul_inv]
    have he := Complex.exp_ne_zero (((2 * Real.pi * r k : ℝ) : ℂ) * Complex.I)
    rw [mul_right_comm, inv_mul_cancel₀ he, one_mul]
  have hG : (G (p, r)).map (starRingEnd ℂ) = G (p, r) := by
    by_cases h0 : dj 0 r ≠ 0
    · simpa only [G, if_pos h0] using hQ 0
    · by_cases h1 : dj 1 r ≠ 0
      · simpa only [G, if_neg h0, if_pos h1] using hQ 1
      · by_cases h2 : dj 2 r ≠ 0
        · simpa only [G, if_neg h0, if_neg h1, if_pos h2] using hQ 2
        · simpa only [G, if_neg h0, if_neg h1, if_neg h2] using hfall
  refine ⟨hG, ?_⟩
  ext i j
  exact Complex.conj_eq_iff_im.mp (congrArg (fun X => X i j) hG)
end GmRealG266
