import A3ScalarRescaleDefs
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Three-dimensional product majorant for the Newton Hessian paired with
a Holder increment of exponent1/3. Its compact mass scales as R^(1/3). -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonCancellation
open KWA3ScalarRescaleDefs MeasureTheory Set Filter Real

def scalarBox (R : ℝ) : Set Spatial := Metric.ball 0 R

def positiveLine (R : ℝ) : ℝ→ℝ :=
  (Ioc 0 R).indicator (fun t : ℝ=>t^(-8/9:ℝ))

def lineMajorant (R t : ℝ) : ℝ := positiveLine R t+positiveLine R (-t)

def productMajorant (R : ℝ) (x : Spatial) : ℝ := ∏i : Fin 3,lineMajorant R (x i)

theorem positive_line_integrable (R : ℝ) : Integrable (positiveLine R) := by
  have hi : IntervalIntegrable (fun t : ℝ=>t^(-8/9:ℝ)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  exact hi.1.integrable_indicator measurableSet_Ioc

theorem line_integrable (R : ℝ) : Integrable (lineMajorant R) :=
  (positive_line_integrable R).add (positive_line_integrable R).comp_neg

theorem product_integrable (R : ℝ) : Integrable (productMajorant R) :=
  Integrable.fintype_prod (fun _ : Fin 3=>line_integrable R)

theorem line_nonneg (R t : ℝ) : 0≤lineMajorant R t := by
  apply add_nonneg <;> apply indicator_nonneg <;> intro x hx
  all_goals exact Real.rpow_nonneg hx.1.le _

theorem product_nonneg (R : ℝ) (x : Spatial) : 0≤productMajorant R x :=
  Finset.prod_nonneg (fun i _=>line_nonneg R (x i))

theorem line_on_box (R t : ℝ) (ht : t≠0) (hR : |t|≤R) :
    lineMajorant R t=|t|^(-8/9:ℝ) := by
  by_cases hp : 0<t
  · have hm : t∈Ioc 0 R := ⟨hp,by simpa [abs_of_pos hp] using hR⟩
    have hn : -t∉Ioc 0 R := by intro h; linarith [h.1]
    simp [lineMajorant,positiveLine,hm,hn,abs_of_pos hp]
  · have hn : t<0 := lt_of_le_of_ne (le_of_not_gt hp) ht
    have hm : -t∈Ioc 0 R := ⟨by linarith,by simpa [abs_of_neg hn] using hR⟩
    have hz : t∉Ioc 0 R := by intro h; linarith [h.1]
    simp [lineMajorant,positiveLine,hm,hz,abs_of_neg hn]

theorem ae_coordinates_nonzero : ∀ᵐx : Spatial,∀i : Fin 3,x i≠0 := by
  rw [ae_all_iff]
  intro i
  exact Measure.ae_eval_ne (fun _ : Fin 3=>(volume : Measure ℝ)) i 0

theorem inverse_power_bound (R : ℝ) (x : Spatial) (hR : ‖x‖≤R)
    (hx : ∀i : Fin 3,x i≠0) : ‖x‖^(-8/3:ℝ)≤productMajorant R x := by
  have hi (i : Fin 3) : ‖x‖^(-8/9:ℝ)≤lineMajorant R (x i) := by
    rw [line_on_box R (x i) (hx i) ((norm_le_pi_norm x i).trans hR)]
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (hx i)) (norm_le_pi_norm x i) (by norm_num)
  have hp := Finset.prod_le_prod
    (fun i (_ : i∈(Finset.univ : Finset (Fin 3)))=>Real.rpow_nonneg (norm_nonneg x) (-8/9))
    (fun i _=>hi i)
  have he : (‖x‖^(-8/9:ℝ))^3=‖x‖^(-8/3:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg x)]
    norm_num
  simpa [productMajorant,he] using hp

theorem positive_line_integral (R : ℝ) (hR : 0≤R) :
    ∫t : ℝ,positiveLine R t=9*R^(1/9:ℝ) := by
  rw [positiveLine,integral_indicator measurableSet_Ioc,
    ←intervalIntegral.integral_of_le hR,
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -8/9))]
  norm_num
  ring

theorem line_integral (R : ℝ) (hR : 0≤R) :
    ∫t : ℝ,lineMajorant R t=18*R^(1/9:ℝ) := by
  simp only [lineMajorant]
  rw [integral_add (positive_line_integrable R) (positive_line_integrable R).comp_neg,
    integral_neg_eq_self,positive_line_integral R hR]
  ring

theorem product_integral (R : ℝ) (hR : 0≤R) :
    ∫x : Spatial,productMajorant R x=5832*R^(1/3:ℝ) := by
  simp only [productMajorant]
  rw [integral_fintype_prod_eq_pow,line_integral R hR]
  have he : (R^(1/9:ℝ))^3=R^(1/3:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hR]
    norm_num
  norm_num [mul_pow,he]

theorem translated_product_integrable (R : ℝ) (a : Spatial) :
    Integrable (fun x : Spatial=>productMajorant R (x-a)) :=
  (product_integrable R).comp_sub_right a

theorem translated_product_integral (R : ℝ) (hR : 0≤R) (a : Spatial) :
    ∫x : Spatial,productMajorant R (x-a)=5832*R^(1/3:ℝ) := by
  rw [integral_sub_right_eq_self,product_integral R hR]

end KWNewtonCancellation
