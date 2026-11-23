import GmOffDiagOverlap159
open GmOffDiagOverlap159
set_option autoImplicit false
namespace GmLatticeSegmentTransport244

theorem iterate_diff_samples244 {E : Type*} [AddCommGroup E] (j : Fin 3)
    (b : (Fin 3 → ℤ) → E) (f : ℝ → E) (n : Fin 3 → ℤ) (h : ℝ)
    (hb : ∀ k : ℕ, k ≤ 6 → b (n + k • ej j) = f ((k : ℝ) * h)) :
    ∀ m k : ℕ, k + m ≤ 6 →
      Nat.iterate (diff j) m b (n + k • ej j) =
        Nat.iterate (fun g : ℝ → E => fun t : ℝ => g (t + h) - g t) m f ((k : ℝ) * h) := by
  intro m
  induction m with
  | zero =>
      intro k hk
      exact hb k (by omega)
  | succ m ih =>
      intro k hk
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change (Nat.iterate (diff j) m b (n + k • ej j + ej j) -
        Nat.iterate (diff j) m b (n + k • ej j)) = _
      have hn : n + k • ej j + ej j = n + (k + 1) • ej j := by
        rw [succ_nsmul]
        abel
      have hr : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by
        push_cast
        ring
      rw [hn, ih (k + 1) (by omega), ih k (by omega), hr]

theorem iterate_diff_segment244 {E : Type*} [AddCommGroup E] (j : Fin 3)
    (b : (Fin 3 → ℤ) → E) (f : ℝ → E) (n : Fin 3 → ℤ) (h : ℝ)
    (hb : ∀ k : ℕ, k ≤ 6 → b (n + k • ej j) = f ((k : ℝ) * h)) :
    Nat.iterate (diff j) 6 b n =
      Nat.iterate (fun g : ℝ → E => fun t : ℝ => g (t + h) - g t) 6 f 0 := by
  simpa only [zero_smul, add_zero, Nat.cast_zero, zero_mul] using
    iterate_diff_samples244 j b f n h hb 6 0 (by omega)

theorem iterate_segment_add244 {E : Type*} [AddCommGroup E] (h : ℝ) (f g : ℝ → E) :
    ∀ m : ℕ, ∀ t : ℝ,
      Nat.iterate (fun F : ℝ → E => fun u : ℝ => F (u + h) - F u) m
          (fun u : ℝ => f u + g u) t =
        Nat.iterate (fun F : ℝ → E => fun u : ℝ => F (u + h) - F u) m f t +
        Nat.iterate (fun F : ℝ → E => fun u : ℝ => F (u + h) - F u) m g t := by
  intro m
  induction m with
  | zero => intro t; rfl
  | succ m ih =>
      intro t
      simp only [Function.iterate_succ_apply']
      rw [ih (t + h), ih t]
      abel
end GmLatticeSegmentTransport244
