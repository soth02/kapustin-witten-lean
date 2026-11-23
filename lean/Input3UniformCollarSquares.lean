import Input3UniformCollarSums
open GmOffDiagSym159 GmAffineEntrySumNorm1301 Input3SeparatedKernel
set_option autoImplicit false
noncomputable section
namespace Input3UniformCollarSquares

theorem square_sum :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 →
      (2*s≤y ∨ 2*y≤s) → ∀ g : Lattice → ℝ, (∀ n, 0≤g n ∧ g n≤N (coeff i y s n)) →
      Summable (fun n => (g n)^2) ∧ (∑' n,(g n)^2) ≤ C*(min y s/max y s)^2*((max y s)⁻¹)^3 := by
  obtain ⟨C,hC,H⟩ := Input3UniformCollarModes.matrix_envelope
  obtain ⟨D,hD,S⟩ := Input3UniformCollarSums.mass
  refine ⟨C^2*D,by positivity,?_⟩
  intro i y s hy hy4 hs hs4 hor g hg
  let M := max y s
  let t := min y s/M
  let e := fun n => Real.exp (-(lam n*M)/4)
  have hM : 0<M := hy.trans_le (le_max_left _ _)
  have ht : 0≤t := div_nonneg (le_min hy.le hs.le) hM.le
  obtain ⟨hsum,hval⟩ := S M hM (max_le hy4 hs4)
  have hd (n) : (g n)^2 ≤ (C*t)^2*e n := by
    have h : g n ≤ (C*t)*e n := (hg n).2.trans (H i y s hy hy4 hs hs4 hor n)
    have he : e n ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg _) hM.le)) (by norm_num))
    have he0 : 0≤e n := (Real.exp_pos _).le
    refine (pow_le_pow_left₀ (hg n).1 h 2).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg he0 (sub_nonneg.mpr he)]) (sq_nonneg _)
  have hs' : Summable (fun n => (C*t)^2*e n) := hsum.mul_left _
  have hf := Summable.of_nonneg_of_le (fun n => sq_nonneg (g n)) hd hs'
  refine ⟨hf,(hf.tsum_le_tsum hd hs').trans ?_⟩
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left hval (sq_nonneg (C*t))).trans_eq
  change _ = C^2*D*t^2*(M⁻¹)^3
  ring

end Input3UniformCollarSquares
