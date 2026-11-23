import GmAffineCoefficients211
import GmSharpAbsorb211
open scoped BigOperators
open GmOffDiagSym159 GmAffineEntrySumNorm1301
set_option autoImplicit false
namespace GmActualFiveRows211
theorem row_coefficient (M S C : ℝ) : ((M+4*S)+6*(4*S))*C = (M+28*S)*C := by ring
theorem horizontal_transfer (ξ : Fin 3 → ℝ) (j k : Fin 3) (y C E : ℝ)
    (hy : 0 ≤ y) (hy4 : y ≤ 4) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hr : 1 ≤ GmActualOrderedBlock207.radius ξ) (K : ℝ → Mat)
    (hK : ∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => K t p q) 0)
    (hjets : ∀ m : ℕ, m ≤ 6 → N (J m K) ≤
      C * ((GmActualOrderedBlock207.radius ξ)⁻¹)^m * E) :
    let Q := fun t : ℝ => (Complex.I * ((y*(ξ k + if k=j then t else 0) : ℝ):ℂ)) • K t
    (∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => Q t p q) 0) ∧
    ∀ m : ℕ, m ≤ 6 → N (J m Q) ≤
      (28*C) * (GmActualOrderedBlock207.radius ξ * ((GmActualOrderedBlock207.radius ξ)⁻¹)^m) * E := by
  let a : ℂ := Complex.I * ((y*ξ k : ℝ):ℂ)
  let b : ℂ := Complex.I * ((y*(if k=j then 1 else 0) : ℝ):ℂ)
  have he : (fun t : ℝ => (Complex.I * ((y*(ξ k + if k=j then t else 0) : ℝ):ℂ)) • K t) =
      (fun t : ℝ => (a+(t:ℂ)*b)•K t) := by
    funext t
    congr 1
    dsimp only [a,b]
    split_ifs <;> push_cast <;> ring
  dsimp only
  rw [he]
  have hs := congrArg (fun F : ℝ → Mat =>
    ∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => F t p q) 0) he
  refine ⟨hs.mpr (scalar_row_smooth a b K hK), ?_⟩
  intro m hm
  apply sharp_scalar_row _ C E hr hC hE a b K hK hjets _ _ m hm
  · simp only [a, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hy]
    calc
      y * |ξ k| ≤ 4 * |ξ k| := mul_le_mul_of_nonneg_right hy4 (abs_nonneg _)
      _ ≤ 4 * GmActualOrderedBlock207.radius ξ :=
        mul_le_mul_of_nonneg_left (GmActualOrderedBlock207.coordinate_bound ξ k) (by norm_num)
  · dsimp only [b]
    split_ifs <;> simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy, hy4]

theorem last_row_transfer (ξ : Fin 3 → ℝ) (j : Fin 3) (y C E : ℝ)
    (hy : 0 ≤ y) (hy4 : y ≤ 4) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hr : 1 ≤ GmActualOrderedBlock207.radius ξ) (K : ℝ → Mat)
    (hK : ∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => K t p q) 0)
    (hjets : ∀ m : ℕ, m ≤ 6 → N (J m K) ≤
      C * ((GmActualOrderedBlock207.radius ξ)⁻¹)^m * E) :
    let Q := fun t : ℝ => (Ac+(y:ℂ)•hCurve ξ j t)*K t
    (∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => Q t p q) 0) ∧
    ∀ m : ℕ, m ≤ 6 → N (J m Q) ≤
      ((N Ac + 28*(∑ k : Fin 3, N (Jc k)))*C) *
      (GmActualOrderedBlock207.radius ξ * ((GmActualOrderedBlock207.radius ξ)⁻¹)^m) * E := by
  let S : ℝ := ∑ k : Fin 3, N (Jc k)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun k _ => N_nonneg _)
  let A : Mat := Ac+(y:ℂ)•hCurve ξ j 0
  let B : Mat := (y:ℂ)•((-Complex.I)•Jc j)
  have he : (fun t : ℝ => (Ac+(y:ℂ)•hCurve ξ j t)*K t) =
      (fun t : ℝ => (A+(t:ℂ)•B)*K t) := by
    funext t
    rw [hCurve_affine]
    dsimp only [A,B]
    congr 1
    simp only [smul_add, smul_smul, add_assoc]
    congr 2
    ring
  dsimp only
  rw [he]
  have hs := congrArg (fun F : ℝ → Mat =>
    ∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => F t p q) 0) he
  refine ⟨hs.mpr (affine_row_smooth A B K hK), ?_⟩
  have hA : N A ≤ (N Ac+4*S)*GmActualOrderedBlock207.radius ξ := by
    have hh := hCurve_bound ξ j
    have hr0 : 0 ≤ GmActualOrderedBlock207.radius ξ := by linarith
    have hna := N_nonneg Ac
    have hn := (N_add Ac ((y:ℂ)•hCurve ξ j 0))
    rw [N_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy] at hn
    have hmul := mul_le_mul_of_nonneg_left hh hy
    have hmul' := mul_le_mul_of_nonneg_right hy4 (mul_nonneg hr0 hS)
    have hconst := mul_le_mul_of_nonneg_left hr hna
    dsimp only [A]
    dsimp only [S] at hS ⊢
    nlinarith
  have hB : N B ≤ 4*S := by
    simp only [B, N_smul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hy]
    exact (mul_le_mul_of_nonneg_left (Jc_bound j) hy).trans
      (mul_le_mul_of_nonneg_right hy4 hS)
  intro m hm
  have hL₁ : 0 ≤ 4*S := mul_nonneg (by norm_num) hS
  have hL₀ : 0 ≤ N Ac+4*S := add_nonneg (N_nonneg _) hL₁
  have hh := sharp_matrix_row _ C E (N Ac+4*S) (4*S) hr hC hE
    hL₀ hL₁ A B K hK hjets hA hB m hm
  have hc := row_coefficient (N Ac) S C
  rw [hc] at hh
  exact hh
end GmActualFiveRows211
