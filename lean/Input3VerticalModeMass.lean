import Input3AllHeightEnvelope
import Input3UniformCollarPhysical

open GmOffDiagSym159 GmAffineEntrySumNorm1301 Input3SeparatedKernel KWTargetPerturbation
set_option autoImplicit false
noncomputable section
namespace Input3UniformNearSymbol

theorem absorb_linear (t : ℝ) (ht : 0≤t) : t*Real.exp (-t) ≤ 2*Real.exp (-t/4) := by
  have h : t ≤ 2*Real.exp (t/2) := by linarith [Real.add_one_le_exp (t/2)]
  calc
    _ ≤ (2*Real.exp (t/2))*Real.exp (-t) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = 2*Real.exp (-t/2) := by rw [mul_assoc,←Real.exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

theorem separated_value_mass :
    ∃ C : ℝ, 0<C ∧ ∀ y s : ℝ, 0<y → y<4 → 0<s → s<4 → y≠s →
    Summable (fun n : Lattice => N (coeff 0 y s n)) ∧
    ∑' n : Lattice, N (coeff 0 y s n) ≤ C*(|y-s| ⁻¹)^3 := by
  obtain ⟨A,hA,ha⟩ := value_envelope
  obtain ⟨B,hB,hb⟩ := Input3UniformCollarSums.mass
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro y s hy hy4 hs hs4 hys
  let d := |y-s|
  have hd : 0<d := abs_pos.mpr (sub_ne_zero.mpr hys)
  have hd4 : d ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨hS,hM⟩ := hb d hd hd4
  have dom (n : Lattice) : N (coeff 0 y s n) ≤ A*Real.exp (-(lam n*d)/4) := by
    apply (ha y s hy hy4.le hs hs4.le n).trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply Real.exp_le_exp.mpr
    have he : 0 ≤ lam n*d := mul_nonneg (Real.sqrt_nonneg _) hd.le
    dsimp only [d] at *; linarith only [he,mul_comm (lam n) |y-s|]
  have hSu := hS.mul_left A
  have hi := Summable.of_nonneg_of_le (fun n => N_nonneg _) dom hSu
  refine ⟨hi,(hi.tsum_le_tsum dom hSu).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hM hA.le).trans_eq (by ring)

theorem separated_row_mass :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → y<4 → 0<s → s<4 → y≠s →
    Summable (fun n : Lattice => N (coeff i y s n)) ∧
    ∑' n : Lattice, N (coeff i y s n) ≤ C*(1+y/|y-s|)*((|y-s|)⁻¹)^3 := by
  obtain ⟨A,hA,ha⟩ := rows
  obtain ⟨B,hB,hb⟩ := Input3UniformCollarSums.mass
  refine ⟨2*A*B,by positivity,?_⟩
  intro i y s hy hy4 hs hs4 hys
  let d := |y-s|
  have hd : 0<d := abs_pos.mpr (sub_ne_zero.mpr hys)
  have hd4 : d ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨hS,hM⟩ := hb d hd hd4
  let M := 2*A*(1+y/d)
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have dom (n : Lattice) : N (coeff i y s n) ≤ M*Real.exp (-(lam n*d)/4) := by
    apply (ha i y s hy hy4.le hs hs4.le n).trans
    let t := lam n*d
    have ht : 0 ≤ t := mul_nonneg (Real.sqrt_nonneg _) hd.le
    change A*(1+lam n*y)*Real.exp (-d*lam n) ≤ M*Real.exp (-t/4)
    rw [show -d*lam n = -t by dsimp [t]; ring,show lam n*y = y/d*t by dsimp [t]; field_simp; ring]
    have h1 := Real.exp_le_exp.mpr (show -t ≤ -t/4 by linarith)
    have h2 := mul_le_mul_of_nonneg_left (absorb_linear t ht) (div_nonneg hy.le hd.le)
    dsimp only [M]
    calc
      _ = A*(Real.exp (-t)+(y/d)*(t*Real.exp (-t))) := by ring
      _ ≤ A*(Real.exp (-t/4)+y/d*(2*Real.exp (-t/4))) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hA.le
      _ ≤ _ := by nlinarith only [mul_nonneg hA.le (Real.exp_pos (-t/4)).le]
  have hSu := hS.mul_left M
  have hi := Summable.of_nonneg_of_le (fun n => N_nonneg _) dom hSu
  refine ⟨hi,(hi.tsum_le_tsum dom hSu).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hM hM0).trans_eq (by dsimp [M,d]; ring)

end Input3UniformNearSymbol
