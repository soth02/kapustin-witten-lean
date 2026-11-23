import Input2ExceptionalGeometryK0
import Input2AngularConnectionEntries

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
noncomputable section
open scoped Matrix BigOperators
open Input2AngularForm Input2CorrectedAngular Input2AngularGauge Input2ExceptionalGeometry Input2ExceptionalChart Input2IntervalPolynomial
namespace Input2ExceptionalGeometryK0

theorem coefficient11 (b r s : ℝ) (_hb : 0<b) (_hr : 0<r) (_hs : s^2=2) :
    normalizer b r * (weight s 1 * weight s 1 * corrected 0 b r s (G (coeff s) b) (Hp (coeff s) b) 1 1) =
    evalPair b r terms11 := by
  have hs4 : s^4=4 := by rw [show s^4=(s^2)^2 by ring,_hs]; norm_num
  simp only [corrected, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Input2ConnectionEntries.w00, Input2ConnectionEntries.w01, Input2ConnectionEntries.w02, Input2ConnectionEntries.w03, Input2ConnectionEntries.w10, Input2ConnectionEntries.w11, Input2ConnectionEntries.w12, Input2ConnectionEntries.w13, Input2ConnectionEntries.w20, Input2ConnectionEntries.w21, Input2ConnectionEntries.w22, Input2ConnectionEntries.w23, Input2ConnectionEntries.w30, Input2ConnectionEntries.w31, Input2ConnectionEntries.w32, Input2ConnectionEntries.w33]
  simp only [normalizer, weight, base_eq, base, Hp, derivative, G, polynomial, coeff,
    delta, tabW, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_apply,
    Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, evalPair, terms11]
  field_simp [_hb.ne',_hr.ne']
  ring_nf
  simp only [_hs,hs4]
  ring

private noncomputable def denCo : List ℤ := [0,0,500000,0,3000000,0,6500000,0,4000000,0,-7000000,0,-14000000,0,-7000000,0,4000000,0,6500000,0,3000000,0,500000]
private noncomputable def mulCo : List ℤ := [0,0,4000000,0,24000000,0,52000000,0,32000000,0,-56000000,0,-112000000,0,-56000000,0,32000000,0,52000000,0,24000000,0,4000000]

theorem chart11 (b r t : ℝ) (hb : b*(1+t^2)=2*t) (hr : r*(1+t^2)=1-t^2) :
    denominator t * evalPair b r terms11 = normalizer b r * Input2ExceptionalMatrixK0.matrix t 1 1 := by
  have h := Formula.identity (.times (.lit denCo) (liftPair 12 terms11))
    (.times (.lit mulCo) (.lit Input2ExceptionalMatrixK0.entry11)) 2305843009213693952 (by decide) (by decide) t
  change value t denCo * Formula.real t (liftPair 12 terms11) = value t mulCo * Input2ExceptionalMatrixK0.matrix t 1 1 at h
  rw [lift_real b r t hb hr 12 terms11 (by decide)] at h
  have hd : value t denCo = denominator t := by
    simp only [denCo,value,denominator,Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg]; ring
  have hm : value t mulCo = normalizer b r * (1+t^2)^12 := by
    have e : normalizer b r * (1+t^2)^12 = 1000000*(b*(1+t^2))^2*(r*(1+t^2))^2*(1+t^2)^8 := by unfold normalizer; ring
    rw [e,hb,hr]
    simp only [mulCo,value,Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg]; ring
  rw [hd,hm] at h
  have hn : (1+t^2)^12 ≠ 0 := by positivity
  apply mul_right_cancel₀ hn
  linear_combination h

end Input2ExceptionalGeometryK0
