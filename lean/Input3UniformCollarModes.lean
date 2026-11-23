import Input3UniformCollarBlocks
import Input3UniformCollarRow
open GmOffDiagSym159 GmAffineEntrySumNorm1301 Input3SeparatedKernel Input3CollarMatrix Input3UniformCollarRow
set_option autoImplicit false
noncomputable section
namespace Input3UniformCollarModes

private theorem zero_terms (t : ℝ) (ht : 0≤t) (ht1 : t≤1) (A B : M24) :
    N ((t:ℂ) • A + ((t^2:ℝ):ℂ) • B) ≤ t*(N A+N B) := by
  have ht2 : t^2 ≤ t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  refine (N_add _ _).trans ?_
  simp only [N_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg (sq_nonneg t)]
  nlinarith only [mul_le_mul_of_nonneg_right ht2 (N_nonneg B)]

theorem matrix_envelope :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 →
      (2*s≤y ∨ 2*y≤s) → ∀ n : Lattice, N (coeff i y s n) ≤
      C*(min y s/max y s)*Real.exp (-(lam n*max y s)/4) := by
  let P := Psize 1 + Psize 2
  have hp : 0≤P := add_nonneg (ps_nonneg _) (ps_nonneg _)
  let A := 11*rowSize*P*K
  let Z := rowSize*GmZeroMode212.E
  have hK : 0<K := by unfold K; positivity
  have hA : 0≤A := by dsimp [A]; have := row_pos; positivity
  have hZ : 0≤Z := mul_nonneg row_pos.le GmZeroMode212.E_nonneg
  refine ⟨1+A+Z,by linarith,?_⟩
  intro i y s hy hy4 hs hs4 hor n
  let M := max y s
  let t := min y s / M
  let U := lam n*M
  let X := if s≤y then kPlus n y s else kMinus n y s
  have hM : 0<M := hy.trans_le (le_max_left _ _)
  have ht : 0≤t := div_nonneg (le_min hy.le hs.le) hM.le
  have hL : 0≤lam n := Real.sqrt_nonneg _
  have hU : 0≤U := mul_nonneg hL hM.le
  have hW : 0≤rowSize*(1+U) := mul_nonneg row_pos.le (by linarith)
  have hrow : N (coeff i y s n) ≤ rowSize*(1+U)*N X := by
    refine (scaled_row i X n y hy.le).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left y s) hL) 1) row_pos.le) (N_nonneg _))
  by_cases hn : n=0
  · subst n
    have hU0 : U=0 := by simp [U,lam,xi]
    have hval : N X ≤ t*GmZeroMode212.E := by
      rcases hor with h|h
      · have hy' : s≤y := by linarith
        dsimp only [X,t,M]
        rw [if_pos hy',min_eq_right hy',max_eq_left hy',kPlus_zero]
        refine (zero_terms _ (div_nonneg hs.le hy.le) ((div_le_one hy).2 hy') _ _).trans
          (mul_le_mul_of_nonneg_left ?_ (div_nonneg hs.le hy.le))
        dsimp [GmZeroMode212.E]; linarith [N_nonneg (Ec 1),N_nonneg (Ec 2)]
      · have hys : y<s := by linarith
        dsimp only [X,t,M]
        rw [if_neg (not_le.mpr hys),min_eq_left hys.le,max_eq_right hys.le,kMinus_zero,GmZeroMode212.N_neg]
        refine (zero_terms _ (div_nonneg hy.le hs.le) ((div_le_one hs).2 hys.le) _ _).trans
          (mul_le_mul_of_nonneg_left ?_ (div_nonneg hy.le hs.le))
        dsimp [GmZeroMode212.E]; linarith [N_nonneg (Ec (-1)),N_nonneg (Ec (-2))]
    change _ ≤ (1+A+Z)*t*Real.exp (-U/4)
    rw [hU0] at hrow ⊢
    norm_num at hrow ⊢
    have hh := hrow.trans (mul_le_mul_of_nonneg_left hval row_pos.le)
    change _ ≤ (1+A+Z)*t
    dsimp only [Z]
    nlinarith only [hh,mul_nonneg hA ht,ht]
  · have hval : N X ≤ 11*t*(1+U)^2*Real.exp (-U/2)*P := by
      rcases hor with h|h
      · have hsy : s≤y := by linarith
        dsimp only [X,t,U,M]
        rw [if_pos hsy,min_eq_right hsy,max_eq_left hsy,kPlus,if_neg hn]
        refine (N_add _ _).trans ?_
        simpa only [P,mul_add] using add_le_add (Input3UniformCollarBlocks.lower n hn 1 (Or.inl rfl) y s hs h hy4)
          (Input3UniformCollarBlocks.lower n hn 2 (Or.inr rfl) y s hs h hy4)
      · have hys : y<s := by linarith
        dsimp only [X,t,U,M]
        rw [if_neg (not_le.mpr hys),min_eq_left hys.le,max_eq_right hys.le,kMinus,if_neg hn]
        refine (N_add _ _).trans ?_
        simpa only [P,mul_add] using add_le_add (Input3UniformCollarBlocks.upper n hn 1 (Or.inl rfl) y s hy h hs4)
          (Input3UniformCollarBlocks.upper n hn 2 (Or.inr rfl) y s hy h hs4)
    refine (hrow.trans (mul_le_mul_of_nonneg_left hval hW)).trans ?_
    change rowSize*(1+U)*(11*t*(1+U)^2*Real.exp (-U/2)*P) ≤ (1+A+Z)*t*Real.exp (-U/4)
    calc
      _ = (11*rowSize*P*t)*((1+U)^3*Real.exp (-U/2)) := by ring
      _ ≤ (11*rowSize*P*t)*(K*Real.exp (-U/4)) :=
        mul_le_mul_of_nonneg_left (absorb U hU) (by have := row_pos; positivity)
      _ = A*t*Real.exp (-U/4) := by dsimp [A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ht) (Real.exp_pos _).le

end Input3UniformCollarModes
