import Input3AllHeightEnvelope
import Input3UniformCollarSums
open GmOffDiagSym159 GmAffineEntrySumNorm1301 Input3SeparatedKernel
set_option autoImplicit false
noncomputable section
namespace Input3ComparableRaw

theorem absorb (L M y d : ℝ) (hL : 0≤L) (hy : 0<y) (hyM : y≤M) (hd : 0<d) (hdM : d≤M) :
    (1+L*y)*Real.exp (-d*L)≤3*M/d*Real.exp (-(L*d)/4) := by
  have hM := hy.trans_le hyM
  have he : 1≤Real.exp (L*d*3/4) := Real.one_le_exp_iff.2 (by positivity)
  have he' : L*d≤2*Real.exp (L*d*3/4) := by linarith [Real.add_one_le_exp (L*d*3/4),mul_nonneg hL hd.le]
  have hnum : (1+L*y)*d≤3*M*Real.exp (L*d*3/4) := by
    have h1 := mul_le_mul_of_nonneg_left he hM.le
    have h2 := mul_le_mul he' hyM hy.le (by positivity)
    nlinarith only [h1,h2,hdM]
  have h := (le_div_iff₀ hd).2 hnum
  have H := mul_le_mul_of_nonneg_right h (Real.exp_pos (-d*L)).le
  have eq : Real.exp (L*d*3/4)*Real.exp (-d*L)=Real.exp (-(L*d)/4) := by
    rw [←Real.exp_add]; congr 1; ring
  calc
    _ ≤ 3*M*Real.exp (L*d*3/4)/d*Real.exp (-d*L) := H
    _ = 3*M/d*(Real.exp (L*d*3/4)*Real.exp (-d*L)) := by ring
    _ = _ := by rw [eq]

theorem squares : ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 →
    y≠s → ∀ g : Lattice → ℝ, (∀ n, 0≤g n ∧ g n≤N (coeff i y s n)) →
      Summable (fun n => (g n)^2) ∧
      (∑' n,(g n)^2)≤C*(max y s)^2*(|y-s|⁻¹)^5 := by
  obtain ⟨A,hA,H⟩ := Input3UniformNearSymbol.rows
  obtain ⟨B,hB,J⟩ := Input3UniformCollarSums.mass
  refine ⟨(3*A)^2*B,by positivity,?_⟩
  intro i y s hy hy4 hs hs4 hn g hg
  let d := |y-s|
  let M := max y s
  let T := A*(3*M/d)
  let e := fun n => Real.exp (-(lam n*d)/4)
  have hM : 0<M := hy.trans_le (le_max_left ..)
  have hd : 0<d := abs_pos.2 (sub_ne_zero.2 hn)
  have hdM : d≤M := abs_le.mpr ⟨by dsimp only [M]; linarith [le_max_right y s],by dsimp only [M]; linarith [le_max_left y s]⟩
  obtain ⟨hsum,hval⟩ := J d hd (hdM.trans (max_le hy4 hs4))
  have hdom (n : Lattice) : (g n)^2≤T^2*e n := by
    have h := (hg n).2.trans (H i y s hy hy4 hs hs4 n)
    have hh := absorb (lam n) M y d (Real.sqrt_nonneg _) hy (le_max_left ..) hd hdM
    have heq : g n≤T*e n := by
      change g n≤A*(1+lam n*y)*Real.exp (-d*lam n) at h
      change g n≤(A*(3*M/d))*Real.exp (-(lam n*d)/4)
      nlinarith only [h,mul_le_mul_of_nonneg_left hh hA.le]
    have he0 : 0≤e n := (Real.exp_pos _).le
    have he1 : e n≤1 := Real.exp_le_one_iff.2 (by have h := mul_nonneg (show 0≤lam n from Real.sqrt_nonneg _) hd.le; linarith)
    refine (pow_le_pow_left₀ (hg n).1 heq 2).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg he0 (sub_nonneg.mpr he1)]) (sq_nonneg _)
  have hT := hsum.mul_left (T^2)
  have hf := Summable.of_nonneg_of_le (fun n => sq_nonneg (g n)) hdom hT
  refine ⟨hf,(hf.tsum_le_tsum hdom hT).trans ?_⟩
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left hval (sq_nonneg T)).trans_eq
  change (A*(3*M/d))^2*(B*(d⁻¹)^3)=(3*A)^2*B*M^2*(d⁻¹)^5
  ring

end Input3ComparableRaw
