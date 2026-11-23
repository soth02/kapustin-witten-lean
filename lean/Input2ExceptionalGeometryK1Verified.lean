import Input2ExceptionalGeometryK1Entry00
import Input2ExceptionalGeometryK1Entry01
import Input2ExceptionalGeometryK1Entry02
import Input2ExceptionalGeometryK1Entry03
import Input2ExceptionalGeometryK1Entry11
import Input2ExceptionalGeometryK1Entry12
import Input2ExceptionalGeometryK1Entry13
import Input2ExceptionalGeometryK1Entry22
import Input2ExceptionalGeometryK1Entry23
import Input2ExceptionalGeometryK1Entry33
import Input2CorrectedIntegration

set_option autoImplicit false
noncomputable section
open scoped Matrix BigOperators
open Input2AngularForm Input2CorrectedAngular Input2AngularGauge Input2ExceptionalGeometry Input2ExceptionalChart Input2IntervalPolynomial
namespace Input2ExceptionalGeometryK1

theorem comparison (b r s t : ℝ) (hb : 0<b) (hr : 0<r) (hs : s^2=2)
    (hbt : b*(1+t^2)=2*t) (hrt : r*(1+t^2)=1-t^2) (i j : Fin 4) :
    denominator t*(weight s i*weight s j*corrected 1 b r s (G (coeff s) b) (Hp (coeff s) b) i j) =
    Input2ExceptionalMatrixK1.matrix t i j := by
  let P := corrected 1 b r s (G (coeff s) b) (Hp (coeff s) b)
  have psym (i j : Fin 4) : P i j=P j i :=
    (congrFun (congrFun (corrected_symmetric 1 b r s _ _
      (symmetric_hp (coeff s) (coeff_symm s) b)) i) j).symm
  have join {x z m : ℝ} (h : normalizer b r*x=z) (q : denominator t*z=normalizer b r*m) :
      denominator t*x=m := by
    apply mul_left_cancel₀ (show normalizer b r ≠ 0 by unfold normalizer; positivity)
    rw [← h] at q
    linear_combination q
  have swap (i j : Fin 4) (h : denominator t*(weight s i*weight s j*P i j) =
      Input2ExceptionalMatrixK1.matrix t i j) : denominator t*(weight s j*weight s i*P j i) = Input2ExceptionalMatrixK1.matrix t j i := by
    rw [psym j i,Input2ExceptionalMatrixK1.symmetric t j i,mul_comm (weight s j) (weight s i)]
    exact h
  fin_cases i <;> fin_cases j
  · exact join (coefficient00 b r s hb hr hs) (chart00 b r t hbt hrt)
  · exact join (coefficient01 b r s hb hr hs) (chart01 b r t hbt hrt)
  · exact join (coefficient02 b r s hb hr hs) (chart02 b r t hbt hrt)
  · exact join (coefficient03 b r s hb hr hs) (chart03 b r t hbt hrt)
  · exact swap 0 1 (join (coefficient01 b r s hb hr hs) (chart01 b r t hbt hrt))
  · exact join (coefficient11 b r s hb hr hs) (chart11 b r t hbt hrt)
  · exact join (coefficient12 b r s hb hr hs) (chart12 b r t hbt hrt)
  · exact join (coefficient13 b r s hb hr hs) (chart13 b r t hbt hrt)
  · exact swap 0 2 (join (coefficient02 b r s hb hr hs) (chart02 b r t hbt hrt))
  · exact swap 1 2 (join (coefficient12 b r s hb hr hs) (chart12 b r t hbt hrt))
  · exact join (coefficient22 b r s hb hr hs) (chart22 b r t hbt hrt)
  · exact join (coefficient23 b r s hb hr hs) (chart23 b r t hbt hrt)
  · exact swap 0 3 (join (coefficient03 b r s hb hr hs) (chart03 b r t hbt hrt))
  · exact swap 1 3 (join (coefficient13 b r s hb hr hs) (chart13 b r t hbt hrt))
  · exact swap 2 3 (join (coefficient23 b r s hb hr hs) (chart23 b r t hbt hrt))
  · exact join (coefficient33 b r s hb hr hs) (chart33 b r t hbt hrt)

theorem actual_psd (b : ℝ) (hb : b ∈ Set.Ioo (0:ℝ) 1) (v : Fin 4 → ℝ) :
    0 ≤ ∑ i, ∑ j, corrected 1 b (Real.sqrt (1-b^2)) (Real.sqrt 2)
      (G (coeff (Real.sqrt 2)) b) (Hp (coeff (Real.sqrt 2)) b) i j * v i * v j := by
  let r := Real.sqrt (1-b^2)
  let s := Real.sqrt 2
  let t := b/(1+r)
  let P := corrected 1 b r s (G (coeff s) b) (Hp (coeff s) b)
  have hr := Input2B4ShiftEntries601.rho_pos b hb
  obtain ⟨ht,ht1,hbt,hrt⟩ := coordinate b r hb.1 hb.2 hr (Input2B4ShiftEntries601.rho_sq b hb)
  have pp := comparison b r s t hb.1 hr (Real.sq_sqrt (by norm_num)) hbt hrt
  have hs : 0<s := Real.sqrt_pos.2 (by norm_num)
  have he (i : Fin 4) : weight s i ≠ 0 := by fin_cases i <;> simp [weight,ne_of_gt hs]
  change 0 ≤ ∑ i, ∑ j, P i j * v i * v j
  rw [Input2L4Sylvester604.quad_congr P (weight s) he v]
  apply nonneg_of_mul_nonneg_right (a := denominator t) _ (denominator_pos t ht ht1)
  have hp := Input2ExceptionalMatrixK1.psd t ht ht1 (fun i => v i/weight s i)
  convert hp using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pp i j]
  change _ = denominator t * (weight s i*weight s j*P i j) * _ * _
  ring

end Input2ExceptionalGeometryK1
