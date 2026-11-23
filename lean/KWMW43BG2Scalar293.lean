import H2Model315
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
noncomputable section

namespace KWMW43BG2Explicit293
open KWA3StaticSlices KWStaticKWAlgebra KWStaticKWDerivatives
open KWStaticKWReconstruction KWEnergyStepC3H2Model315

/-- Literal contract289 denominator, in spatial order `(x,w,y)`. -/
noncomputable def Q (z : SpatialPoint) : ℝ :=
  z 0 ^ 2 + z 1 ^ 2 + (4/3 : ℝ) * z 2 ^ 2

/-- Literal project connection, in field order `(tau,x,w,y)` and fiber order `(T,X,Y)`. -/
noncomputable def explicitA (z : SpatialPoint) : Fields :=
  ![0, ![2*z 1/Q z,0,0], ![-2*z 0/Q z,0,0], 0]

/-- Literal project Higgs field; all four slots are retained. -/
noncomputable def explicitPhi (z : SpatialPoint) : Fields :=
  ![![(z 0^2+z 1^2+4*z 2^2)/(z 2*Q z),0,0],
    ![0,(z 0^2-z 1^2)/(z 2*Q z),2*z 0*z 1/(z 2*Q z)],
    ![0,-2*z 0*z 1/(z 2*Q z),(z 0^2-z 1^2)/(z 2*Q z)],0]

theorem Q_pos (z : SpatialPoint) (hz : 0 < z 2) : 0 < Q z := by
  unfold Q
  nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_pos_of_pos hz]

theorem scalar_den_pos (p : Point) (hp : 0 < p 3) :
    0 < p 3 * (p 1 ^ 2 + p 2 ^ 2 + (4/3 : ℝ) * p 3 ^ 2) := by
  apply mul_pos hp
  nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_pos_of_pos hp]

theorem U2_coord_x (p : Point) (hp : 0 < p 3) :
    coordDeriv U2 p 1 = 2*p 1/(p 1^2+p 2^2+(4/3 : ℝ)*p 3^2) := by
  unfold coordDeriv slice
  have he : (fun s => U2 (Function.update p 1 s)) =
      (fun s => Real.log (p 3*(s^2+p 2^2+(4/3 : ℝ)*p 3^2))) := by
    funext s
    simp [U2, Function.update_apply]
  rw [he]
  have hd := (((((hasDerivAt_id (p 1)).pow 2).add_const (p 2^2)).add_const
    ((4/3 : ℝ)*p 3^2)).const_mul (p 3)).log (ne_of_gt (scalar_den_pos p hp))
  simp only [id_eq] at hd
  rw [hd.deriv]
  have hq : p 1^2+p 2^2+(4/3 : ℝ)*p 3^2 ≠ 0 :=
    (mul_ne_zero_iff.mp (ne_of_gt (scalar_den_pos p hp))).2
  field_simp [ne_of_gt hp, hq]
  <;> ring

theorem U2_coord_w (p : Point) (hp : 0 < p 3) :
    coordDeriv U2 p 2 = 2*p 2/(p 1^2+p 2^2+(4/3 : ℝ)*p 3^2) := by
  unfold coordDeriv slice
  have he : (fun s => U2 (Function.update p 2 s)) =
      (fun s => Real.log (p 3*(p 1^2+s^2+(4/3 : ℝ)*p 3^2))) := by
    funext s
    simp [U2, Function.update_apply]
  rw [he]
  have hd := (((((hasDerivAt_id (p 2)).pow 2).const_add (p 1^2)).add_const
    ((4/3 : ℝ)*p 3^2)).const_mul (p 3)).log (ne_of_gt (scalar_den_pos p hp))
  simp only [id_eq] at hd
  rw [hd.deriv]
  have hq : p 1^2+p 2^2+(4/3 : ℝ)*p 3^2 ≠ 0 :=
    (mul_ne_zero_iff.mp (ne_of_gt (scalar_den_pos p hp))).2
  field_simp [ne_of_gt hp, hq]
  <;> ring

theorem U2_coord_y (p : Point) (hp : 0 < p 3) :
    coordDeriv U2 p 3 =
      (p 1^2+p 2^2+4*p 3^2)/(p 3*(p 1^2+p 2^2+(4/3 : ℝ)*p 3^2)) := by
  unfold coordDeriv slice
  have he : (fun s => U2 (Function.update p 3 s)) =
      (fun s => Real.log (s*(p 1^2+p 2^2+(4/3 : ℝ)*s^2))) := by
    funext s
    simp [U2, Function.update_apply]
  rw [he]
  have hd := ((hasDerivAt_id (p 3)).mul
    ((((hasDerivAt_id (p 3)).pow 2).const_mul (4/3 : ℝ)).const_add
      (p 1^2+p 2^2))).log (ne_of_gt (scalar_den_pos p hp))
  simp only [id_eq] at hd
  rw [hd.deriv]
  congr 1
  ring

theorem U2_amplitude (p : Point) (hp : 0 < p 3) :
    Real.exp (-U2 p) = 1/(p 3*(p 1^2+p 2^2+(4/3 : ℝ)*p 3^2)) := by
  rw [Real.exp_neg, U2, Real.exp_log (scalar_den_pos p hp)]
  simp only [one_div]

end KWMW43BG2Explicit293
