import Input3InteriorWaveJet
import Input3InteriorBranchEnvelope
open Set GmOffDiagSym159 GmAffineEntrySumNorm1301 Input3SeparatedKernel Input3AllPeriod KWTargetPerturbation
set_option autoImplicit false
noncomputable section
namespace Input3InteriorSmooth

theorem freq_bound (k : ℕ) (n : Lattice) (j : Fin 3) : |frequency k n j|≤radius k n := by
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => frequency k n j^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  rw [←radius_sq] at h
  exact (abs_le_of_sq_le_sq h (radius_nonneg ..))

theorem angle_bound (k : ℕ) (n : Lattice) (v : Point) : ‖angle k n v‖≤3*radius k n*‖v‖ := by
  rw [angle_apply,norm_mul,Complex.norm_I,one_mul]
  apply (norm_sum_le ..).trans
  have H (j : Fin 3) : ‖(frequency k n j:ℂ)*(v j.castSucc:ℂ)‖≤radius k n*‖v‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real]
    exact mul_le_mul (freq_bound ..) (norm_le_pi_norm v j.castSucc) (norm_nonneg _) (radius_nonneg ..)
  exact (Finset.sum_le_sum (fun j _ => H j)).trans_eq (by simp;ring)

def symbolCost : ℝ := ∑ j : Fin 3,‖matrixAction (Jc j)‖

theorem symbolCost_nonneg : 0≤symbolCost := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem symbol_cost (k : ℕ) (n : Lattice) : ‖matrixAction (symbol k n)‖≤radius k n*symbolCost := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (radius_nonneg ..) symbolCost_nonneg)
  intro x
  change ‖(symbol k n).mulVec x‖≤_
  simp only [symbol,Matrix.smul_mulVec_assoc,norm_smul,norm_neg,Complex.norm_I,one_mul]
  have eq : (∑ j : Fin 3, (frequency k n j:ℂ) • Jc j).mulVec x=∑ j : Fin 3, (frequency k n j:ℂ) • (Jc j).mulVec x := by simp only [Fin.sum_univ_three,Matrix.add_mulVec,Matrix.smul_mulVec_assoc]
  rw [eq]
  apply (norm_sum_le ..).trans
  have H (j : Fin 3) : ‖(frequency k n j:ℂ) • (Jc j).mulVec x‖≤radius k n*(‖matrixAction (Jc j)‖*‖x‖) := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (freq_bound ..) ((matrixAction (Jc j)).le_opNorm x) (norm_nonneg _) (radius_nonneg ..)
  exact (Finset.sum_le_sum (fun j _ => H j)).trans_eq (by rw [←Finset.mul_sum,←Finset.sum_mul];exact (mul_assoc ..).symm)

theorem tangent_bound (k : ℕ) (n : Lattice) (v : Point) :
    ‖tangent k n v‖≤((3+symbolCost)*‖v‖)*(1+radius k n) := by
  have hK : 0≤(3+symbolCost)*‖v‖*(1+radius k n) := by
    have := symbolCost_nonneg;have := radius_nonneg k n;positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro x
  change ‖angle k n v • x + v 3 • matrixAction (symbol k n) x‖≤_
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul]
  have h := ((matrixAction (symbol k n)).le_opNorm x).trans (mul_le_mul_of_nonneg_right (symbol_cost k n) (norm_nonneg x))
  apply (add_le_add (mul_le_mul_of_nonneg_right (angle_bound k n v) (norm_nonneg x))
    (mul_le_mul (norm_le_pi_norm v 3) h (norm_nonneg _) (norm_nonneg _))).trans
  nlinarith only [mul_nonneg (norm_nonneg v) (norm_nonneg x), mul_nonneg (mul_nonneg symbolCost_nonneg (norm_nonneg v)) (norm_nonneg x)]

theorem normal_bound (v : Point) : ‖normal v‖≤‖matrixAction Ac‖*‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  change ‖v 3 • matrixAction Ac x‖≤_
  rw [norm_smul]
  exact (mul_le_mul (norm_le_pi_norm v 3) ((matrixAction Ac).le_opNorm x) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)

end Input3InteriorSmooth
