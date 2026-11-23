import DiracMassScale
import KernelLocalPairing
import KernelDifferencePointwise
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace KWKernelL8Tail
open KWTargetPerturbation MeasureTheory Set Real

def tailWeight (R : ℝ) (z : Point) : ℝ :=
  {z : Point | R ≤ ‖z‖}.indicator (fun z => ‖z‖ ^ (-32/7 : ℝ)) z

def tailMass : ℝ := ∫ z : Point, tailWeight 1 z

theorem tail_nonneg (R : ℝ) (z : Point) : 0 ≤ tailWeight R z :=
  indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) z

theorem tail_measurable (R : ℝ) : Measurable (tailWeight R) := by
  exact (measurable_norm.pow_const _).indicator (measurableSet_le measurable_const measurable_norm)

theorem tail_one_bound (z : Point) :
    tailWeight 1 z ≤ (2 : ℝ)^(16/7 : ℝ)*(1+‖z‖^2)^(-16/7 : ℝ) := by
  by_cases hz : 1 ≤ ‖z‖
  · rw [tailWeight, indicator_of_mem (show z∈{z : Point | 1≤‖z‖} from hz)]
    have hn : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz
    have hp : 0 < (1+‖z‖^2)/2 := by positivity
    have hl : (1+‖z‖^2)/2 ≤ ‖z‖^2 := by nlinarith
    have hh := Real.rpow_le_rpow_of_nonpos hp hl (by norm_num : (-16/7 : ℝ) ≤ 0)
    have he : (‖z‖^2)^(-16/7 : ℝ)=‖z‖^(-32/7 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]
      norm_num
    rw [he] at hh
    calc
      _ ≤ ((1+‖z‖^2)/2)^(-16/7 : ℝ) := hh
      _ = _ := by
        rw [Real.div_rpow (by positivity : 0 ≤ 1+‖z‖^2) (by norm_num : (0:ℝ)≤2)]
        rw [show (-16/7:ℝ)=-(16/7) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
        simp only [div_inv_eq_mul]
        ring
  · rw [tailWeight, indicator_of_not_mem (show z∉{z : Point | 1≤‖z‖} from hz)]
    positivity

theorem tail_one_integrable : Integrable (tailWeight 1) := by
  have hi : Integrable (fun z : Point => (1+‖z‖^2)^(-16/7 : ℝ)) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := Point) (μ := volume)
      (r := 32/7) (by norm_num)
    convert h using 1; norm_num
  apply (hi.const_mul ((2:ℝ)^(16/7:ℝ))).mono' (tail_measurable 1).aestronglyMeasurable
  filter_upwards [] with z
  simpa [Real.norm_of_nonneg (tail_nonneg 1 z)] using tail_one_bound z

theorem tail_mass_nonneg : 0 ≤ tailMass :=
  integral_nonneg (tail_nonneg 1)

theorem tail_scaling (R : ℝ) (hR : 0<R) (z : Point) :
    tailWeight R (R • z)=R^(-32/7 : ℝ)*tailWeight 1 z := by
  have hn : ‖R • z‖=R*‖z‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]
  have he : R≤‖R • z‖ ↔ 1≤‖z‖ := by rw [hn]; constructor <;> intro hh <;> nlinarith
  by_cases hz : 1≤‖z‖
  · rw [tailWeight, indicator_of_mem (show R • z∈{z : Point | R≤‖z‖} from he.mpr hz),tailWeight,indicator_of_mem (show z∈{z : Point | 1≤‖z‖} from hz),hn]
    exact Real.mul_rpow hR.le (norm_nonneg z)
  · rw [tailWeight,indicator_of_not_mem (show R • z∉{z : Point | R≤‖z‖} from mt he.mp hz),tailWeight,indicator_of_not_mem (show z∉{z : Point | 1≤‖z‖} from hz),mul_zero]

theorem tail_integrable (R : ℝ) (hR : 0<R) : Integrable (tailWeight R) := by
  apply (integrable_comp_smul_iff volume (tailWeight R) hR.ne').mp
  simpa only [tail_scaling R hR] using tail_one_integrable.const_mul (R^(-32/7 : ℝ))

theorem tail_integral (R : ℝ) (hR : 0<R) :
    (∫z : Point,tailWeight R z)=R^(-4/7 : ℝ)*tailMass := by
  have hs := Measure.integral_comp_smul_of_nonneg volume (tailWeight R) R (hR := hR.le)
  have hn : Module.finrank ℝ Point=4 := by simp
  simp only [tail_scaling R hR,integral_const_mul,hn,smul_eq_mul] at hs
  have hp : R^4*R^(-32/7 : ℝ)=R^(-4/7 : ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hR]
    norm_num
  calc
    _ = R^4*(R^(-32/7 : ℝ)*tailMass) := by
      rw [show R^(-32/7 : ℝ)*tailMass=(R^4)⁻¹*(∫z : Point,tailWeight R z) from hs]
      field_simp
    _ = _ := by rw [← mul_assoc,hp]

end KWKernelL8Tail


