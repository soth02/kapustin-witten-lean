import Input3LowRows
import Input3UniformCollarModes
import Input3SecondLow
open Input3UniformModes Input3SeparatedKernel GmOffDiagSym159 GmOffDiagOverlap159 GmAffineEntrySumNorm1301
open Input3SecondDifference
set_option autoImplicit false
noncomputable section
namespace Input3LowStencil

/-- A stencil may meet the separately defined zero mode even as both heights approach zero. -/
theorem envelope :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
      0<y → y≤4 → 0<s → s≤4 → (2*s≤y ∨ 2*y≤s) →
      ∀ n : Lattice, (∀ k, |(n k:ℝ)|≤12) →
      N ((diff j)^[2] (coeff i y s) n) ≤
        C*(min y s/max y s)*(max y s)*(weight n)⁻¹*Real.exp (-(lam n*max y s)/4) := by
  obtain ⟨A,hA,ha⟩ := Input3LowRows.residual
  obtain ⟨B,hB,hb⟩ := Input3UniformCollarModes.matrix_envelope
  let D := 52*(A+2*B)
  refine ⟨4*D*37*Real.exp 52,by dsimp [D]; positivity,?_⟩
  intro i j y s hy hy4 hs hs4 hor n hn
  let M := max y s
  let t := min y s / M
  let f := coeff i y s
  have hM : 0<M := hy.trans_le (le_max_left _ _)
  have hM4 : M≤4 := max_le hy4 hs4
  have ht : 0≤t := div_nonneg (le_min hy.le hs.le) hM.le
  have hw : weight n≤37 := by simp only [weight,Fin.sum_univ_three]; linarith [hn 0,hn 1,hn 2]
  have hw1 := weight_step n j
  have hw2 := weight_step (n+ej j) j
  have hL (m : Lattice) (hm : weight m≤39) : lam m≤52 := by
    have hh := lambda_le m
    have hπ : Real.pi/3 * (∑ k : Fin 3, |(m k:ℝ)|) ≤
        (4/3)*(∑ k : Fin 3, |(m k:ℝ)|) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (Finset.sum_nonneg fun k _ => abs_nonneg _)
    unfold weight at hm
    linarith
  have raw (m : Lattice) : N (f m)≤B*t := by
    refine (hb i y s hy hy4 hs hs4 hor m).trans (mul_le_of_le_one_right (mul_nonneg hB.le ht) ?_)
    exact Real.exp_le_one_iff.2 (by have h := mul_nonneg (show 0≤lam m from Real.sqrt_nonneg _) hM.le; change -(lam m*M)/4≤0; linarith)
  have bounds (m : Lattice) (hm : weight m≤39) : N (f m-f 0)≤D*t*M := by
    by_cases h : lam m*M≤1
    · have h1 := ha i y s hy hs m h
      have h2 := mul_le_mul_of_nonneg_right (hL m hm) hM.le
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hA.le ht)
      dsimp only [D]
      change N (f m-f 0) ≤ A*t*(lam m*M) at h1
      nlinarith only [h1,h3,mul_nonneg hB.le (mul_nonneg ht hM.le)]
    · have h1 := (N_sub_le _ _).trans (add_le_add (raw m) (raw 0))
      have h2 := (le_of_not_ge h).trans (mul_le_mul_of_nonneg_right (hL m hm) hM.le)
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hB.le ht)
      dsimp only [D]
      nlinarith only [h1,h3,mul_nonneg hA.le (mul_nonneg ht hM.le)]
  have hrough : N ((diff j)^[2] f n) ≤ 4*D*t*M := by
    change N ((f (n+ej j+ej j)-f (n+ej j))-(f (n+ej j)-f n)) ≤ _
    have he (m m' : Lattice) : f m-f m'=(f m-f 0)-(f m'-f 0) := by abel
    rw [he (n+ej j+ej j) (n+ej j),he (n+ej j) n]
    refine (N_sub_le _ _).trans ((add_le_add (N_sub_le _ _) (N_sub_le _ _)).trans ?_)
    linarith [bounds n (by linarith),bounds (n+ej j) (by linarith),bounds (n+ej j+ej j) (by linarith)]
  have hE : 1 ≤ Real.exp 52*Real.exp (-(lam n*M)/4) := by
    rw [←Real.exp_add]
    apply Real.one_le_exp_iff.2
    nlinarith only [mul_le_mul (hL n (by linarith)) hM4 hM.le (by norm_num : (0:ℝ)≤52)]
  have hW : 1≤37*(weight n)⁻¹ := by rw [←div_eq_mul_inv,le_div_iff₀ (weight_pos n)]; simpa using hw
  have hD : 0≤D := by dsimp [D]; positivity
  refine hrough.trans ?_
  calc
    4*D*t*M ≤ 4*D*t*M*((37*(weight n)⁻¹)*(Real.exp 52*Real.exp (-(lam n*M)/4))) := by
      apply le_mul_of_one_le_right (by positivity)
      simpa using mul_le_mul hW hE (by norm_num : (0:ℝ)≤1) (by positivity)
    _ = _ := by change _ = 4*D*37*Real.exp 52*t*M*(weight n)⁻¹*Real.exp (-(lam n*M)/4); ring

end Input3LowStencil
