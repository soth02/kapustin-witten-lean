import Input3MovingEnvelope
import Input3DiscreteInterpolation
open GmOffDiagSym159 GmAffineEntrySumNorm1301 GmOffDiagOverlap159 Input3SeparatedKernel Input3UniformModes Input3LatticeShells
set_option autoImplicit false
noncomputable section
namespace Input3MovingMass

theorem exp_squares : ∃ B : ℝ, 0<B ∧ ∀ (d A : ℝ), 0<d → d≤4 → 0≤A →
    ∀ f : Lattice → ℝ, (∀ n, 0≤f n ∧ f n≤A*Real.exp (-(lam n*d)/16)) →
      Summable (fun n => (f n)^2) ∧ (∑' n,(f n)^2)≤B*A^2*(d⁻¹)^3 := by
  obtain ⟨C,hC,H⟩ := Input3UniformCollarSums.mass
  refine ⟨64*C,by positivity,?_⟩
  intro d A hd hd4 hA f hf
  obtain ⟨hs,hb⟩ := H (d/4) (by positivity) (by linarith)
  let e := fun n => Real.exp (-(lam n*(d/4))/4)
  have hdom (n) : f n^2≤A^2*e n := by
    have he : Real.exp (-(lam n*d)/16)=e n := by dsimp [e]; congr 1; ring
    have h := (hf n).2
    rw [he] at h
    have he1 : e n≤1 := Real.exp_le_one_iff.2 (by have h := mul_nonneg (show 0≤lam n from Real.sqrt_nonneg _) hd.le; linarith)
    apply (pow_le_pow_left₀ (hf n).1 h 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg (show 0≤e n from (Real.exp_pos _).le) (sub_nonneg.mpr he1)]) (sq_nonneg _)
  have Hs : Summable (fun n => A^2*e n) := hs.mul_left _
  have Hi := Summable.of_nonneg_of_le (fun n => sq_nonneg (f n)) hdom Hs
  refine ⟨Hi,(Hi.tsum_le_tsum hdom Hs).trans ?_⟩
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq
  field_simp; ring

theorem raw_squares : ∃ B : ℝ, 0<B ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 →
    y≠s → ∀ k l : Fin 24,
      (∑' n, ‖coeff i y s n k l‖^2)≤B*(min y s)^2*(|y-s|⁻¹)^5 := by
  obtain ⟨A,hA,H⟩ := Input3MovingEnvelope.raw
  obtain ⟨B,hB,K⟩ := exp_squares
  refine ⟨B*A^2,by positivity,?_⟩
  intro i y s hy hy4 hs hs4 hn k l
  let d := |y-s|
  let m := min y s
  have hd : 0<d := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hm : 0<m := lt_min hy hs
  have hd4 : d≤4 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hp := K d (A*(m/d)) hd hd4 (by positivity) (fun n => ‖coeff i y s n k l‖) (fun n => ⟨norm_nonneg _,by
    apply (entry_le _ _ _).trans ((H i y s hy hy4 hs hs4 hn n).trans ?_)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h := mul_nonneg (show 0≤lam n from Real.sqrt_nonneg _) hd.le
    change -(lam n*d)/4≤-(lam n*d)/16; linarith⟩)
  apply hp.2.trans_eq
  change B*(A*(m/d))^2*(d⁻¹)^3=B*A^2*m^2*(d⁻¹)^5
  ring

theorem xi_bound (n : Lattice) (j : Fin 3) : |xi n j|≤2*weight n := by
  have h1 := Input3HRGuard.abs_xi_le_lam244 n j
  have h2 := Input3UniformModes.lambda_le n
  unfold weight
  have hπ := mul_le_mul_of_nonneg_right (show Real.pi/3≤2 by linarith [Real.pi_lt_four])
    (Finset.sum_nonneg (s:=Finset.univ) (fun k _ => abs_nonneg (n k:ℝ)))
  linarith only [h1,h2,hπ]

end Input3MovingMass
