import Input3CollarBlocks
import Input3CollarSummable
open GmOffDiagSym159 GmAffineEntrySumNorm1301 Input3SeparatedKernel Input3CollarColumns Input3CollarMatrix
set_option autoImplicit false
noncomputable section
namespace Input3CollarModes

noncomputable def gap (y : ℝ) := min (y/2) ((4-y)/2)

noncomputable def B (y : ℝ) := rowSize*((D y+4)*(Psize 1+Psize 2))
noncomputable def Z (y : ℝ) := rowSize*((1+y⁻¹)*GmZeroMode212.E)

theorem nonzero (y : ℝ) (hy : 0<y) (hy4 : y<4) (i : Fin 5) (n : Lattice) (hn : n≠0) :
    (∀ s : ℝ, 0<s → s≤y/2 → N (coeff i y s n) ≤
      s*(B y*(1+lam n)^2*Real.exp (-gap y*lam n))) ∧
    (∀ s : ℝ, (4+y)/2≤s → s≤4 → N (coeff i y s n) ≤ B y*(1+lam n)^2*Real.exp (-gap y*lam n)) := by
  let L := lam n
  let P := Psize 1+Psize 2
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hP : 0 ≤ P := add_nonneg (ps_nonneg _) (ps_nonneg _)
  have hD : 0 ≤ D y+4 := by dsimp [D]; positivity
  have hW : 0 ≤ rowSize*(1+L) := mul_nonneg row_pos.le (by linarith)
  constructor
  · intro s hs hs'
    have hb := add_le_add (Input3CollarBlocks.lower n hn 1 (Or.inl rfl) y s hy hy4.le hs)
      (Input3CollarBlocks.lower n hn 2 (Or.inr rfl) y s hy hy4.le hs)
    have he : Real.exp (-(y-s)*L) ≤ Real.exp (-gap y*L) := by
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_right _ hL
      dsimp [gap]; linarith [min_le_left (y/2) ((4-y)/2)]
    have hE := mul_le_mul_of_nonneg_left he (mul_nonneg hD (mul_nonneg hL hs.le))
    have hval : N (kPlus n y s) ≤ (D y+4)*(L*s)*Real.exp (-gap y*L)*P := by
      rw [kPlus,if_neg hn]
      refine (N_add _ _).trans (hb.trans ?_)
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_right hE hP
    rw [coeff,if_pos (by linarith : s≤y)]
    refine (row_bound i _ n y hy.le hy4.le).trans ((mul_le_mul_of_nonneg_left hval hW).trans ?_)
    change rowSize*(1+L)*((D y+4)*(L*s)*Real.exp (-gap y*L)*P) ≤ s*(rowSize*((D y+4)*P)*(1+L)^2*Real.exp (-gap y*L))
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg row_pos.le hD) hP) hs.le)
      (mul_nonneg (show 0≤1+L by linarith) (Real.exp_pos (-gap y*L)).le)]
  · intro s hs hs'
    have hys : y<s := by linarith
    have hb := add_le_add (Input3CollarBlocks.upper n hn 1 (Or.inl rfl) y s hy hys.le hs')
      (Input3CollarBlocks.upper n hn 2 (Or.inr rfl) y s hy hys.le hs')
    have he : Real.exp (-(s-y)*L) ≤ Real.exp (-gap y*L) := by
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_right _ hL
      dsimp [gap]; linarith [min_le_right (y/2) ((4-y)/2)]
    have hval : N (kMinus n y s) ≤ (D y+4)*Real.exp (-gap y*L)*P := by
      rw [kMinus,if_neg hn]
      refine (N_add _ _).trans (hb.trans ?_)
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hD) hP
    rw [coeff,if_neg (not_le.mpr hys)]
    refine (row_bound i _ n y hy.le hy4.le).trans ((mul_le_mul_of_nonneg_left hval hW).trans ?_)
    change rowSize*(1+L)*((D y+4)*Real.exp (-gap y*L)*P) ≤ rowSize*((D y+4)*P)*(1+L)^2*Real.exp (-gap y*L)
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg row_pos.le hD) hP)
      (mul_nonneg (mul_nonneg hL (show 0≤1+L by linarith)) (Real.exp_pos (-gap y*L)).le)]

theorem zero (y : ℝ) (hy : 0<y) (hy4 : y<4) (i : Fin 5) :
    (∀ s : ℝ, 0<s → s≤y/2 → N (coeff i y s 0) ≤ s*Z y) ∧
    (∀ s : ℝ, (4+y)/2≤s → s≤4 → N (coeff i y s 0) ≤ Z y) := by
  have hL : lam 0 = 0 := by simp [lam,xi]
  have hZ := GmZeroMode212.E_nonneg
  have hz : GmZeroMode212.E ≤ (1+y⁻¹)*GmZeroMode212.E := by
    nlinarith [mul_nonneg (inv_pos.mpr hy).le hZ]
  have hr (X : M24) : N (mult i X 0 y) ≤ rowSize*N X := by
    simpa [hL] using row_bound i X 0 y hy.le hy4.le
  constructor
  · intro s hs hs'
    let t := s/y
    have ht : 0 ≤ t := div_nonneg hs.le hy.le
    have ht1 : t ≤ 1 := (div_le_one hy).2 (by linarith)
    have ht2 : t^2 ≤ t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
    have hx : N (kPlus 0 y s) ≤ t*GmZeroMode212.E := by
      rw [kPlus_zero]
      refine (N_add _ _).trans ?_
      simp only [N_smul,Complex.norm_real,Real.norm_eq_abs]
      change |t| * N (Ec (-1)) + |t^2| * N (Ec (-2)) ≤ _
      rw [abs_of_nonneg ht,abs_of_nonneg (sq_nonneg t)]
      dsimp only [GmZeroMode212.E]
      nlinarith only [mul_le_mul_of_nonneg_right ht2 (N_nonneg (Ec (-2))),
        mul_nonneg ht (N_nonneg (Ec 1)),mul_nonneg ht (N_nonneg (Ec 2))]
    rw [coeff,if_pos (by linarith : s≤y)]
    refine (hr _).trans ((mul_le_mul_of_nonneg_left hx row_pos.le).trans ?_)
    dsimp [Z,t]
    rw [div_eq_mul_inv]
    nlinarith only [mul_nonneg (mul_nonneg hs.le row_pos.le) hZ]
  · intro s hs hs'
    have hys : y<s := by linarith
    rw [coeff,if_neg (not_le.mpr hys)]
    have h := GmZeroMode212.kernel_bound false y s hy (hy.trans hys) hys.le
    exact (hr _).trans ((mul_le_mul_of_nonneg_left h row_pos.le).trans (mul_le_mul_of_nonneg_left hz row_pos.le))

theorem envelope (y : ℝ) (hy : 0<y) (hy4 : y<4) :
    ∃ b : Lattice → ℝ, Summable b ∧ (∀ n, 0 ≤ b n) ∧
      (∀ (i : Fin 5) (s : ℝ), 0<s → s≤y/2 → ∀ n, N (coeff i y s n) ≤ s*b n) ∧
      (∀ (i : Fin 5) (s : ℝ), (4+y)/2≤s → s≤4 → ∀ n, N (coeff i y s n) ≤ b n) := by
  let C := B y + Z y
  let W := fun n => (1+lam n)^2*Real.exp (-gap y*lam n)
  have hB : 0 ≤ B y := by dsimp [B,D]; have := ps_nonneg 1; have := ps_nonneg 2; have := row_pos; positivity
  have hZ : 0 ≤ Z y := mul_nonneg row_pos.le (mul_nonneg (by positivity) GmZeroMode212.E_nonneg)
  have hW (n) : 0 ≤ W n := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hW0 : W 0 = 1 := by simp [W,lam,xi]
  have hd : 0<gap y := lt_min (by linarith) (by linarith)
  refine ⟨fun n => C*W n,(Input3CollarSummable.polynomial _ hd).mul_left C,
    fun n => mul_nonneg (add_nonneg hB hZ) (hW n),?_,?_⟩
  · intro i s hs hs' n
    by_cases hn : n=0
    · subst n
      simp only [hW0,mul_one]
      exact ((zero y hy hy4 i).1 s hs hs').trans (mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) hs.le)
    · have h := (nonzero y hy hy4 i n hn).1 s hs hs'
      rw [mul_assoc (B y)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (hW n)) hs.le)
  · intro i s hs hs' n
    by_cases hn : n=0
    · subst n
      simp only [hW0,mul_one]
      exact ((zero y hy hy4 i).2 s hs hs').trans (by dsimp [C]; linarith)
    · have h := (nonzero y hy hy4 i n hn).2 s hs hs'
      rw [mul_assoc (B y)] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (hW n))

end Input3CollarModes
