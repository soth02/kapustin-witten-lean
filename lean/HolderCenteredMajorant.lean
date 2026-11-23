import KernelLocalMajorant
import KernelDerivativeBounds

/-! The positive Holder margin makes the literal fourth-order kernel
derivative locally integrable in four dimensions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace KWHolderCenteredMajorant
open KWTargetPerturbation MeasureTheory Set Real

def positiveLine (alpha R : ℝ) : ℝ→ℝ :=
  (Ioc 0 R).indicator (fun t : ℝ=>t^(-1+alpha/4))

def lineMajorant (alpha R t : ℝ) : ℝ := positiveLine alpha R t+positiveLine alpha R (-t)

def productMajorant (alpha R : ℝ) (z : Point) : ℝ :=
  ∏i : Fin 4,lineMajorant alpha R (z i)

def marginConstant (alpha : ℝ) : ℝ := (8/alpha)^4

theorem positive_line_integrable (alpha R : ℝ) (ha : 0<alpha) :
    Integrable (positiveLine alpha R) := by
  have hi : IntervalIntegrable (fun t : ℝ=>t^(-1+alpha/4)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  exact hi.1.integrable_indicator measurableSet_Ioc

theorem line_integrable (alpha R : ℝ) (ha : 0<alpha) :
    Integrable (lineMajorant alpha R) :=
  (positive_line_integrable alpha R ha).add (positive_line_integrable alpha R ha).comp_neg

theorem product_integrable (alpha R : ℝ) (ha : 0<alpha) :
    Integrable (productMajorant alpha R) :=
  Integrable.fintype_prod (fun _ : Fin 4=>line_integrable alpha R ha)

theorem line_nonneg (alpha R t : ℝ) : 0≤lineMajorant alpha R t := by
  apply add_nonneg <;> apply indicator_nonneg <;> intro x hx
  all_goals exact Real.rpow_nonneg hx.1.le _

theorem product_nonneg (alpha R : ℝ) (z : Point) : 0≤productMajorant alpha R z :=
  Finset.prod_nonneg (fun i _=>line_nonneg alpha R (z i))

theorem line_on_box (alpha R t : ℝ) (ht : t≠0) (hR : |t|≤R) :
    lineMajorant alpha R t=|t|^(-1+alpha/4) := by
  by_cases hp : 0<t
  · have hm : t∈Ioc 0 R := ⟨hp,by simpa [abs_of_pos hp] using hR⟩
    have hn : -t∉Ioc 0 R := by intro h; linarith [h.1]
    simp [lineMajorant,positiveLine,hm,hn,abs_of_pos hp]
  · have hn : t<0 := lt_of_le_of_ne (le_of_not_gt hp) ht
    have hm : -t∈Ioc 0 R := ⟨by linarith,by simpa [abs_of_neg hn] using hR⟩
    have hz : t∉Ioc 0 R := by intro h; linarith [h.1]
    simp [lineMajorant,positiveLine,hm,hz,abs_of_neg hn]

theorem inverse_power_bound (alpha R : ℝ) (ha : alpha<1) (z : Point)
    (hR : ‖z‖≤R) (hz : ∀i : Fin 4,z i≠0) :
    ‖z‖^(-4+alpha)≤productMajorant alpha R z := by
  have hi (i : Fin 4) : ‖z‖^(-1+alpha/4)≤lineMajorant alpha R (z i) := by
    rw [line_on_box alpha R (z i) (hz i) ((norm_le_pi_norm z i).trans hR)]
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (hz i)) (norm_le_pi_norm z i) (by linarith)
  have h := Finset.prod_le_prod
    (fun i (_ : i∈(Finset.univ : Finset (Fin 4)))=>Real.rpow_nonneg (norm_nonneg z) (-1+alpha/4))
    (fun i _=>hi i)
  have hp : (‖z‖^(-1+alpha/4))^4=‖z‖^(-4+alpha) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg z)]
    congr 1; ring
  simpa [productMajorant,hp] using h

theorem positive_line_integral (alpha R : ℝ) (ha : 0<alpha) (hR : 0≤R) :
    (∫t : ℝ,positiveLine alpha R t)=(4/alpha)*R^(alpha/4) := by
  rw [positiveLine,integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le hR,
    integral_rpow (Or.inl (by linarith : (-1:ℝ) < -1+alpha/4))]
  rw [show (-1+alpha/4+1:ℝ)=alpha/4 by ring,Real.zero_rpow (by positivity : alpha/4≠0)]
  field_simp
  ring

theorem line_integral (alpha R : ℝ) (ha : 0<alpha) (hR : 0≤R) :
    (∫t : ℝ,lineMajorant alpha R t)=(8/alpha)*R^(alpha/4) := by
  simp only [lineMajorant]
  rw [integral_add (positive_line_integrable alpha R ha) (positive_line_integrable alpha R ha).comp_neg,
    integral_neg_eq_self,positive_line_integral alpha R ha hR]
  ring

theorem product_integral (alpha R : ℝ) (ha : 0<alpha) (hR : 0≤R) :
    (∫z : Point,productMajorant alpha R z)=marginConstant alpha*R^alpha := by
  simp only [productMajorant]
  rw [integral_fintype_prod_eq_pow,line_integral alpha R ha hR]
  have hp : (R^(alpha/4))^4=R^alpha := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hR]
    congr 1; ring
  simp only [Fintype.card_fin,mul_pow,hp,marginConstant]

end KWHolderCenteredMajorant


