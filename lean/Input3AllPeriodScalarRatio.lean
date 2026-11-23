import Input3AllPeriodModes
import Input3UniformCollarColumns
open GmOffDiagSym159 Input3SeparatedKernel Input3CollarBlocks Input3UniformCollarColumns
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

def scalarConst (a : ℕ) (L : ℝ) := (7+Real.exp (4*L)*|qa a L|)*(1+(4*L)^a)*Real.exp (4*L)

theorem scalarConst_pos (a : ℕ) {L : ℝ} (hL : 0<L) : 0<scalarConst a L := by dsimp [scalarConst];positivity

theorem scalar_ratio (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) {L x z : ℝ}
    (hL : 0<L) (hz : 0<z) (hzx : z≤x) (hx4 : x≤4) :
    |(V p a (L*x)-R p a (L*x)*qa a L)*R q a (L*z)| ≤ scalarConst a L*(z/x) := by
  let U := L*x
  let E := Real.exp (4*L)
  let t := z/x
  have hx := hz.trans_le hzx
  have hU : 0<U := mul_pos hL hx
  have hU4 : U≤4*L := by dsimp [U]; nlinarith [mul_le_mul_of_nonneg_left hx4 hL.le]
  have t0 : 0≤t := (div_pos hz hx).le
  have t1 : t≤1 := (div_le_one hx).mpr hzx
  have e0 : 0<E := Real.exp_pos _
  have eU : Real.exp U≤E := Real.exp_le_exp.mpr hU4
  have ez : Real.exp (L*z)≤E := Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hzx hL.le).trans hU4)
  have hv := decaying_order p a ha U hU
  have hn : 0≤(U⁻¹)^a := pow_nonneg (inv_nonneg.mpr hU.le) _
  have bv : |V p a U| ≤ 7*(1+(U⁻¹)^a) := by
    apply hv.trans;exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hU.le))
  have br : |R p a U| ≤ E := by
    cases p
    · exact (Input3CollarColumns.regular a U hU).2.1.trans eU
    · exact (Input3CollarColumns.regular a U hU).1.1.trans eU
  have ba : |V p a U-R p a U*qa a L| ≤ (7+E*|qa a L|)*(1+(U⁻¹)^a) := by
    have h := abs_sub (V p a U) (R p a U*qa a L)
    rw [abs_mul] at h
    nlinarith only [h,bv,mul_le_mul_of_nonneg_right br (abs_nonneg (qa a L)),mul_nonneg (mul_nonneg e0.le (abs_nonneg (qa a L))) hn]
  have bb : |R q a (L*z)| ≤ (L*z)^a*E := (regular_order q a ha _ (mul_pos hL hz)).trans
    (mul_le_mul_of_nonneg_left ez (pow_nonneg (mul_pos hL hz).le _))
  have ht : t^a≤t := by
    rcases ha with rfl|rfl
    · simp
    · nlinarith only [mul_nonneg t0 (sub_nonneg.mpr t1)]
  have he : (1+(U⁻¹)^a)*(L*z)^a=(1+U^a)*t^a := by
    rw [show L*z=U*t by dsimp [U,t];field_simp;ring,mul_pow,inv_pow]
    field_simp [hU.ne'];ring
  rw [abs_mul]
  apply (mul_le_mul ba bb (abs_nonneg _) (by positivity)).trans
  change _ ≤ scalarConst a L*t
  calc
    _ = (7+E*|qa a L|)*((1+(U⁻¹)^a)*(L*z)^a)*E := by ring
    _ = (7+E*|qa a L|)*((1+U^a)*t^a)*E := by rw [he]
    _ ≤ (7+E*|qa a L|)*((1+(4*L)^a)*t)*E := by gcongr
    _ = _ := by dsimp [scalarConst,E];ring

end Input3AllPeriod
