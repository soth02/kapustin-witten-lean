import Input3LowBlocks
import Input3UniformCollarRow
open GmOffDiagSym159 GmAffineEntrySumNorm1301 Input3SeparatedKernel Input3CollarMatrix
set_option autoImplicit false
noncomputable section
namespace Input3LowRows

private theorem two (r : ℝ) (hr : 0≤r) (hr1 : r≤1) (X Y : M24) :
    N ((r:ℂ) • X + ((r^2:ℝ):ℂ) • Y) ≤ r*(N X+N Y) := by
  have h : r^2≤r := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1)]
  refine (N_add _ _).trans ?_
  simp only [N_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg (sq_nonneg r)]
  nlinarith only [mul_le_mul_of_nonneg_right h (N_nonneg Y)]

theorem zero_size (y s : ℝ) (hy : 0<y) (hs : 0<s) :
    N (if s≤y then kPlus 0 y s else kMinus 0 y s) ≤ (min y s/max y s)*GmZeroMode212.E := by
  by_cases h : s≤y
  · rw [if_pos h,min_eq_right h,max_eq_left h,kPlus_zero]
    refine (two _ (div_nonneg hs.le hy.le) ((div_le_one hy).2 h) _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (div_nonneg hs.le hy.le))
    dsimp [GmZeroMode212.E]; linarith [N_nonneg (Ec 1),N_nonneg (Ec 2)]
  · have hh := le_of_not_ge h
    rw [if_neg h,min_eq_left hh,max_eq_right hh,kMinus_zero,GmZeroMode212.N_neg]
    refine (two _ (div_nonneg hy.le hs.le) ((div_le_one hs).2 hh) _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (div_nonneg hy.le hs.le))
    dsimp [GmZeroMode212.E]; linarith [N_nonneg (Ec (-1)),N_nonneg (Ec (-2))]

private theorem row_symbol (i : Fin 5) (X : M24) (n : Lattice) (y : ℝ) (hy : 0≤y) :
    N (mult i X n y - mult i X 0 y) ≤ (1+Jsize)*(lam n*y)*N X := by
  have hL : 0≤lam n := Real.sqrt_nonneg _
  have hJ := Js_nonneg
  have hN := N_nonneg X
  have hB : 0≤(1+Jsize)*(lam n*y)*N X := by positivity
  have ht (j : Fin 3) : N ((Complex.I*((y*xi n j:ℝ):ℂ)) • X) ≤ (1+Jsize)*(lam n*y)*N X := by
    rw [N_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hy]
    apply mul_le_mul_of_nonneg_right _ hN
    nlinarith only [mul_le_mul_of_nonneg_left (GmOffDiagonalValues215.coordinate_le n j) hy,
      mul_nonneg hJ (mul_nonneg hL hy)]
  fin_cases i
  · simpa [mult,N] using hB
  · simpa [mult,xi] using ht 0
  · simpa [mult,xi] using ht 1
  · simpa [mult,xi] using ht 2
  · change N ((Ac+(y:ℂ) • Hn n)*X-(Ac+(y:ℂ) • Hn 0)*X) ≤ _
    rw [GmZeroMode212.Hn_zero,smul_zero,add_zero,add_mul,add_sub_cancel_left]
    refine (N_mul ((y:ℂ) • Hn n) X).trans (mul_le_mul_of_nonneg_right ?_ hN)
    rw [N_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy]
    nlinarith only [mul_le_mul_of_nonneg_left (h_bound n) hy,mul_nonneg hL hy]

/-- Low scaled frequency, including coincident heights, with subtraction of the literal zero mode. -/
theorem residual :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → 0<s → ∀ n : Lattice,
      lam n*max y s≤1 → N (coeff i y s n-coeff i y s 0) ≤ C*(min y s/max y s)*(lam n*max y s) := by
  let A := Input3LowOuter.C*(Psize 1+Psize 2)
  let C := 1+2*rowSize*A+(1+Jsize)*GmZeroMode212.E
  have hA : 0≤A := mul_nonneg Input3LowOuter.Cpos.le (add_nonneg (ps_nonneg _) (ps_nonneg _))
  have hE := GmZeroMode212.E_nonneg
  have hJ := Js_nonneg
  have hR := row_pos
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro i y s hy hs n hU
  let X := fun m => if s≤y then kPlus m y s else kMinus m y s
  let t := min y s/max y s
  let U := lam n*max y s
  have hL : 0≤lam n := Real.sqrt_nonneg _
  have ht : 0≤t := div_nonneg (le_min hy.le hs.le) (hy.trans_le (le_max_left _ _)).le
  have hu : 0≤U := mul_nonneg hL (hy.trans_le (le_max_left _ _)).le
  have hyU : lam n*y ≤ U := mul_le_mul_of_nonneg_left (le_max_left _ _) hL
  have h0 : N (X 0) ≤ t*GmZeroMode212.E := zero_size y s hy hs
  have hv : N (X n-X 0) ≤ A*t*U := Input3LowBlocks.value y s hy hs n hU
  have he : coeff i y s n - coeff i y s 0 =
      mult i (X n-X 0) n y + (mult i (X 0) n y-mult i (X 0) 0 y) := by
    have hh := GmLatticeValues213.mult_add i (X n-X 0) (X 0) n y
    rw [sub_add_cancel] at hh
    change mult i (X n) n y - mult i (X 0) 0 y = _
    rw [hh]; abel
  rw [he]
  refine (N_add _ _).trans ((add_le_add (Input3UniformCollarRow.scaled_row i _ n y hy.le)
    (row_symbol i (X 0) n y hy.le)).trans ?_)
  have h1 : rowSize*(1+lam n*y)*N (X n-X 0) ≤ (2*rowSize)*(A*t*U) := by
    apply mul_le_mul _ hv (N_nonneg _) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left (hyU.trans hU) hR.le]
  have h2 : (1+Jsize)*(lam n*y)*N (X 0) ≤ (1+Jsize)*U*(t*GmZeroMode212.E) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hyU (by linarith)) h0 (N_nonneg _) (by positivity)
  change _ ≤ C*t*U
  dsimp only [C]
  nlinarith only [h1,h2,mul_nonneg ht hu]

end Input3LowRows
