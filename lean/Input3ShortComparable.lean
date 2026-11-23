import Input3LowRows
import Input3AllHeightEnvelope
import Input3SecondLow
open Input3UniformModes Input3SeparatedKernel GmOffDiagSym159 GmOffDiagOverlap159 GmAffineEntrySumNorm1301
open Input3SecondDifference
set_option autoImplicit false
noncomputable section
namespace Input3ShortComparable

/-- A stencil may meet the separately defined zero mode even as both heights approach zero. -/
theorem envelope :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
      0<y → y≤4 → 0<s → s≤4 →
      ∀ n : Lattice, (∀ k, |(n k:ℝ)|≤12) →
      N ((diff j)^[2] (coeff i y s) n) ≤
        C*(max y s)*(weight n)⁻¹*Real.exp (-(|y-s| *lam n)/4) := by
  obtain ⟨A,hA,ha⟩ := Input3LowRows.residual
  obtain ⟨B,hB,hb⟩ := Input3UniformNearSymbol.rows
  let D := 52*(A+418*B)
  refine ⟨4*D*37*Real.exp 52,by dsimp [D]; positivity,?_⟩
  intro i j y s hy hy4 hs hs4 n hn
  let M := max y s
  let f := coeff i y s
  have hM : 0<M := hy.trans_le (le_max_left _ _)
  have hM4 : M≤4 := max_le hy4 hs4
  have ht : min y s/M≤1 := (div_le_one hM).2 ((min_le_left y s).trans (le_max_left y s))
  have hdiff : |y-s|≤M := abs_le.mpr ⟨by dsimp [M]; linarith [le_max_right y s],by dsimp [M]; linarith [le_max_left y s]⟩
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
  have raw (m : Lattice) (hm : weight m≤39) : N (f m)≤209*B := by
    have hL := hL m hm
    have hL0 : 0≤lam m := Real.sqrt_nonneg _
    have he : Real.exp (-|y-s| *lam m)≤1 := Real.exp_le_one_iff.2 (by nlinarith only [mul_nonneg (abs_nonneg (y-s)) hL0])
    have hx := mul_le_mul hL hy4 hy.le (by norm_num : (0:ℝ)≤52)
    refine (hb i y s hy hy4 hs hs4 m).trans ?_
    have h := mul_le_mul (mul_le_mul_of_nonneg_left (show 1+lam m*y≤209 by linarith only [hx]) hB.le) he (Real.exp_pos _).le (by positivity)
    linarith only [h]
  have bounds (m : Lattice) (hm : weight m≤39) : N (f m-f 0)≤D*M := by
    by_cases h : lam m*M≤1
    · have h1 := ha i y s hy hs m h
      have h2 := mul_le_mul_of_nonneg_right (hL m hm) hM.le
      have Hm := mul_nonneg (show 0≤lam m from Real.sqrt_nonneg _) hM.le
      have hs' := mul_le_mul_of_nonneg_right ht (mul_nonneg hA.le Hm)
      change N (f m-f 0) ≤ A*(min y s/M)*(lam m*M) at h1
      dsimp only [D]
      nlinarith only [h1,hs',mul_le_mul_of_nonneg_left h2 hA.le,mul_nonneg hB.le hM.le]
    · have h1 := (N_sub_le _ _).trans (add_le_add (raw m hm) (raw 0 (by norm_num [weight])))
      have h2 := (le_of_not_ge h).trans (mul_le_mul_of_nonneg_right (hL m hm) hM.le)
      dsimp only [D]
      nlinarith only [h1,mul_le_mul_of_nonneg_left h2 hB.le,mul_nonneg hA.le hM.le]
  have hrough : N ((diff j)^[2] f n) ≤ 4*D*M := by
    change N ((f (n+ej j+ej j)-f (n+ej j))-(f (n+ej j)-f n)) ≤ _
    have he (m m' : Lattice) : f m-f m'=(f m-f 0)-(f m'-f 0) := by abel
    rw [he (n+ej j+ej j) (n+ej j),he (n+ej j) n]
    refine (N_sub_le _ _).trans ((add_le_add (N_sub_le _ _) (N_sub_le _ _)).trans ?_)
    linarith [bounds n (by linarith),bounds (n+ej j) (by linarith),bounds (n+ej j+ej j) (by linarith)]
  have hE : 1 ≤ Real.exp 52*Real.exp (-(|y-s| *lam n)/4) := by
    rw [←Real.exp_add]
    apply Real.one_le_exp_iff.2
    nlinarith only [mul_le_mul (hL n (by linarith)) (hdiff.trans hM4) (abs_nonneg _) (by norm_num : (0:ℝ)≤52)]
  have hW : 1≤37*(weight n)⁻¹ := by rw [←div_eq_mul_inv,le_div_iff₀ (weight_pos n)]; simpa using hw
  have hD : 0≤D := by dsimp [D]; positivity
  refine hrough.trans ?_
  calc
    4*D*M ≤ 4*D*M*((37*(weight n)⁻¹)*(Real.exp 52*Real.exp (-(|y-s| *lam n)/4))) := by
      apply le_mul_of_one_le_right (by positivity)
      simpa using mul_le_mul hW hE (by norm_num : (0:ℝ)≤1) (by positivity)
    _ = _ := by change _ = 4*D*37*Real.exp 52*M*(weight n)⁻¹*Real.exp (-(|y-s| *lam n)/4); ring

end Input3ShortComparable

