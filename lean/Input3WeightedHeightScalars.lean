import Input3OneSidedChartDerivative
open Set Filter KWOneSided419
open Input3OneSidedCut (scale scale_eq scale_low smooth_scale)
open KWTargetPerturbation (Point)
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3WeightedRawDescent

theorem scale_pos (y : ℝ) : 0<scale y := by
  by_cases h : y<1
  · rw [scale_low h];norm_num
  · have hy : 0<y := by linarith
    rw [scale_eq hy];exact div_pos (rS1_pos hy) hy

def valueFactor (μ y : ℝ) := (scale y)^(-μ)
def gradFactor (μ y : ℝ) := scale y*valueFactor μ y
def lowerFactor (μ : ℝ) (i : Fin 4) (y : ℝ) :=
  ((-μ)*deriv rS1 y)*((Pi.single i 1:Point) 3)*valueFactor μ y

theorem smooth_value (μ y : ℝ) : ContDiffAt ℝ ∞ (valueFactor μ) y :=
  (Real.contDiffAt_rpow_const_of_ne (p:=-μ) (scale_pos y).ne').comp y (smooth_scale y)

theorem smooth_grad (μ y : ℝ) : ContDiffAt ℝ ∞ (gradFactor μ) y :=
  (smooth_scale y).mul (smooth_value μ y)

theorem smooth_lower (μ : ℝ) (i : Fin 4) (y : ℝ) (hy : y<4) : ContDiffAt ℝ ∞ (lowerFactor μ i) y := by
  have hd := Input3OneSidedCut.smooth_derivative (g:=rS1) (fun _ _ => rS1_contDiff.contDiffAt) hy
  exact ((contDiffAt_const.mul hd).mul contDiffAt_const).mul (smooth_value μ y)

theorem scale_times_height {y : ℝ} (hy : 0<y) : scale y*y=rS1 y := by rw [scale_eq hy,div_mul_cancel₀ _ hy.ne']

theorem value_identity (μ : ℝ) {y : ℝ} (hy : 0<y) : valueFactor μ y*y^(-μ)=(rS1 y)^(-μ) := by
  unfold valueFactor
  rw [←Real.mul_rpow (scale_pos y).le hy.le,scale_times_height hy]

theorem grad_identity (μ : ℝ) {y : ℝ} (hy : 0<y) : gradFactor μ y*y^(-μ)*y=rS1 y*(rS1 y)^(-μ) := by
  unfold gradFactor
  rw [mul_assoc _ _ (y^(-μ)),value_identity μ hy, mul_right_comm,scale_times_height hy]

theorem lower_identity (μ : ℝ) (i : Fin 4) {y : ℝ} (hy : 0<y) :
    lowerFactor μ i y*y^(-μ) =
      rS1 y * (((Pi.single i 1:Point) 3) * (((-μ)*(rS1 y)^(-μ-1)) * deriv rS1 y)) := by
  unfold lowerFactor
  rw [mul_assoc _ _ (y^(-μ)),value_identity μ hy]
  have ee : (rS1 y)^(-μ-1)*rS1 y=(rS1 y)^(-μ) := by
    convert (Real.rpow_add_one (rS1_pos hy).ne' (-μ-1)).symm using 1
    congr 1;ring
  rw [←ee]
  ring

end Input3WeightedRawDescent
