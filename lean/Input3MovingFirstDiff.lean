import Input3MovingMass
import Input3ComparableSquares
import Input3ExteriorSquares
open GmOffDiagSym159 GmAffineEntrySumNorm1301 GmOffDiagOverlap159 Input3SeparatedKernel Input3UniformModes
set_option autoImplicit false
noncomputable section
namespace Input3MovingFirstDiff

theorem second_squares : ∃ B : ℝ, 0<B ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
    0<y → y≤4 → 0<s → s≤4 → y≠s → ∀ k l : Fin 24,
    (∑' n, ‖((diff j)^[2] (coeff i y s) n) k l‖^2)≤B*(min y s)^2*|y-s|⁻¹ := by
  obtain ⟨A,hA,H⟩ := Input3ComparableSquares.second
  obtain ⟨C,hC,K⟩ := Input3ExteriorSquares.second
  refine ⟨max (4*A) C,lt_of_lt_of_le hC (le_max_right ..),?_⟩
  intro i j y s hy hy4 hs hs4 hn k l
  let M := max y s
  let m := min y s
  let d := |y-s|
  have hM : 0<M := hy.trans_le (le_max_left ..)
  have hm : 0<m := lt_min hy hs
  have hd : 0<d := abs_pos.2 (sub_ne_zero.mpr hn)
  have hdM : d≤M := abs_le.mpr ⟨by dsimp only [M]; linarith [le_max_right y s],by dsimp only [M]; linarith [le_max_left y s]⟩
  by_cases hc : M≤2*m
  · apply (H i j y s hy hy4 hs hs4 hc hn k l).2.trans
    have hsq := pow_le_pow_left₀ hM.le hc 2
    change A*M^2*d⁻¹≤max (4*A) C*m^2*d⁻¹
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hd.le)
    nlinarith only [mul_le_mul_of_nonneg_left hsq hA.le,mul_le_mul_of_nonneg_right (le_max_left (4*A) C) (sq_nonneg m)]
  · have he : 2*s≤y ∨ 2*y≤s := by
      rcases le_total y s with h|h
      · right; dsimp [M,m] at hc; rw [max_eq_right h,min_eq_left h] at hc; linarith
      · left; dsimp [M,m] at hc; rw [max_eq_left h,min_eq_right h] at hc; linarith
    apply (K i j y s hy hy4 hs hs4 he k l).2.trans
    change C*(m/M)^2*M≤max (4*A) C*m^2*d⁻¹
    rw [show C*(m/M)^2*M=C*m^2*M⁻¹ by field_simp; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)) (inv_anti₀ hd hdM) (inv_nonneg.mpr hM.le) (by positivity)

theorem first_squares : ∃ B : ℝ, 0<B ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
    0<y → y<4 → 0<s → s<4 → y≠s → ∀ k l : Fin 24,
    (∑' n, ‖diff j (fun n => coeff i y s n k l) n‖^2)≤B*(min y s)^2*(|y-s|⁻¹)^3 := by
  obtain ⟨A,hA,H⟩ := Input3MovingMass.raw_squares
  obtain ⟨C,hC,K⟩ := second_squares
  refine ⟨A+C,by positivity,?_⟩
  intro i j y s hy hy4 hs hs4 hn k l
  let d := |y-s|
  let m := min y s
  let f := fun n => coeff i y s n k l
  have hd : 0<d := abs_pos.mpr (sub_ne_zero.mpr hn)
  have raw := H i y s hy hy4.le hs hs4.le hn k l
  have sec := K i j y s hy hy4.le hs hs4.le hn k l
  have h := Input3DiscreteInterpolation.interp f (summable_coeff i hy hy4 hs hs4 hn k l) j d hd
  apply h.trans ((add_le_add (mul_le_mul_of_nonneg_left raw (sq_nonneg d)) (mul_le_mul_of_nonneg_left sec (sq_nonneg d⁻¹))).trans_eq ?_)
  change d^2*(A*m^2*(d⁻¹)^5)+(d⁻¹)^2*(C*m^2*d⁻¹)=(A+C)*m^2*(d⁻¹)^3
  field_simp; ring

theorem summable_sq {f : Lattice → ℂ} (h : Summable fun n => ‖f n‖) : Summable fun n => ‖f n‖^2 := by
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg (‖f n‖)) _ (h.mul_left (∑' k, ‖f k‖))
  intro n
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (h.le_tsum n (fun _ _ => norm_nonneg _)) (norm_nonneg _)

end Input3MovingFirstDiff
