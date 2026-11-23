import GmLiteralFiniteMatrix202
import GmOffDiagSym159
open scoped BigOperators
open GmOffDiagSym159
set_option autoImplicit false
namespace GmActualOrderedBlock207

/-- Entire-curve algebra: no positivity or nonvanishing radius is required. -/
theorem ordered_expansion (E D : M24) (v : Fin 3 → ℝ) (r pp pm mp mm : ℝ) :
    let T := ((r⁻¹ : ℝ) : ℂ) • ((-Complex.I) • ∑ k, (v k : ℂ) • Jc k)
    (pp : ℂ) • E + (pm : ℂ) • (E * T) +
        (mp : ℂ) • (T * E) + (mm : ℂ) • D =
      (pp : ℂ) • E +
        (∑ k : Fin 3, ((pm * (v k / r) : ℝ) : ℂ) • ((-Complex.I) • (E * Jc k))) +
        (∑ k : Fin 3, ((mp * (v k / r) : ℝ) : ℂ) • ((-Complex.I) • (Jc k * E))) +
        (mm : ℂ) • D := by
  dsimp
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Finset.smul_sum, smul_smul, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_inv, div_eq_mul_inv]
  simp only [Fin.sum_univ_three]
  ext h k
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  simp only [Complex.real_smul]
  push_cast
  ring

noncomputable def radius (ξ : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ k, (ξ k)^2)
noncomputable def transverse (ξ : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  ∑ k ∈ Finset.univ.erase j, (ξ k)^2

theorem transverse_nonneg (ξ : Fin 3 → ℝ) (j : Fin 3) : 0 ≤ transverse ξ j := by
  exact Finset.sum_nonneg (fun k _ => sq_nonneg (ξ k))

theorem split_radius (ξ : Fin 3 → ℝ) (j : Fin 3) :
    (ξ j)^2 + transverse ξ j = ∑ k, (ξ k)^2 := by
  exact Finset.add_sum_erase Finset.univ (fun k => (ξ k)^2) (Finset.mem_univ j)

theorem curve_radicand (ξ : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    (∑ k : Fin 3, (ξ k + if k = j then t else 0)^2) =
      (ξ j + t)^2 + transverse ξ j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
  simp only [if_neg hk, add_zero]

theorem coordinate_bound (ξ : Fin 3 → ℝ) (j : Fin 3) : |ξ j| ≤ radius ξ := by
  have h := transverse_nonneg ξ j
  have hs := split_radius ξ j
  have hn : 0 ≤ ∑ k : Fin 3, (ξ k)^2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hr := Real.sq_sqrt hn
  have ha := sq_abs (ξ j)
  have hp := Real.sqrt_nonneg (∑ k : Fin 3, (ξ k)^2)
  unfold radius
  nlinarith [abs_nonneg (ξ j)]

end GmActualOrderedBlock207
