import Input1PuncturedEnergy
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory KWKerRealSourceBindCore717 Input1StepACutoff Input1CapExtension
open scoped Topology ContDiff
namespace Input1TwoCutoffs

theorem error_integrable (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (g : Sphere → V)
    (hm : Integrable (fun p => ‖g p‖^2) area) : Integrable (error θ g) area := by
  let A (p : Sphere) := (deriv θ (tau p))^2 * (1 - (tau p)^2)
  have hA : Continuous A := (((hθ.continuous_deriv (by simp)).comp continuous_tau).pow 2).mul
    (continuous_const.sub (continuous_tau.pow 2))
  obtain ⟨C,hC⟩ := (isCompact_range hA.norm).bddAbove
  apply (hm.const_mul C).mono'
    (show AEStronglyMeasurable (error θ g) area from by
      rw [show error θ g = (fun p => A p * ‖g p‖^2) from funext (fun p => error_eq θ g p)]
      exact hA.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  apply ae_of_all area
  intro p
  rw [error_eq,norm_mul,Real.norm_eq_abs (‖g p‖^2),abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hC (Set.mem_range_self p)) (sq_nonneg _)

theorem product_error (θ κ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hκ : ContDiff ℝ ∞ κ)
    (br : ∀ t, |θ t| ≤ 1 ∧ |κ t| ≤ 1) (g : Sphere → V) (p : Sphere) :
    error (fun t => θ t * κ t) g p ≤ 2 * (error θ g p + error κ g p) := by
  let t := tau p
  have hb := br t
  have h (a b : ℝ) (h : |b| ≤ 1) : (a*b)^2 ≤ a^2 := by
    rw [mul_pow]
    apply mul_le_of_le_one_right (sq_nonneg _)
    nlinarith [sq_abs b, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+|b| by positivity)]
  have hder : deriv (fun t => θ t * κ t) t = deriv θ t * κ t + θ t * deriv κ t :=
    deriv_mul ((hθ.differentiable (by simp)) t) ((hκ.differentiable (by simp)) t)
  have hsq : (deriv (fun t => θ t * κ t) t)^2 ≤ 2*((deriv θ t)^2 + (deriv κ t)^2) := by
    rw [hder]
    have ha := h (deriv θ t) (κ t) hb.2
    have hc := h (deriv κ t) (θ t) hb.1
    nlinarith [sq_nonneg (deriv θ t * κ t - θ t * deriv κ t)]
  have hn : 0 ≤ 1-t^2 := by rw [← Input1Case2Quotient.horizontal_sq]; positivity
  simp only [error_eq]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hn) (sq_nonneg _)).trans_eq (by dsimp [t]; ring)

theorem with_cap (l : ℝ) (G : Space → V) (hG : ContDiffOn ℝ ∞ G domain)
    (hom : ∀ c : ℝ, 0 < c → ∀ x ∈ domain, G (c • x) = c ^ (-l) • G x)
    (hPDE : Input1PuncturedEnergy.CartesianEquation G)
    (gint : Integrable (fun p : Sphere => ‖G p.val‖^2) area)
    (e s : ℝ) (he : 0 < e) (hs : 0 < s) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (hk : ∀ t, |κ t| ≤ 1) (hkzero : ∀ t : ℝ, 1-t < s → κ t = 0 ∧ deriv κ t = 0) :
    (2-l*(l-1)) * (∫ p : Sphere, ‖(chi e (tau p) * κ (tau p)) • G p.val‖^2 ∂area) ≤
      2*((∫ p : Sphere, error (chi e) (fun q : Sphere => G q.val) p ∂area) +
         ∫ p : Sphere, error κ (fun q : Sphere => G q.val) p ∂area) := by
  let θ (t : ℝ) := chi e t * κ t
  have hθ : ContDiff ℝ ∞ θ := (chi_smooth e).mul hκ
  have hd (t : ℝ) : deriv θ t = deriv (chi e) t * κ t + chi e t * deriv κ t :=
    deriv_mul (((chi_smooth e).differentiable (by simp)) t) ((hκ.differentiable (by simp)) t)
  have mask (p : Sphere) (hh : ¬(e ≤ tau p ∧ s ≤ rho p.val)) : θ (tau p) = 0 ∧ deriv θ (tau p) = 0 := by
    rw [hd]
    dsimp only [θ]
    by_cases ht : tau p < e
    · simp [chi_zero he ht.le, chi_deriv_off he (fun h => (not_le.mpr ht) h.1)]
    · have hτ : 0 ≤ tau p := he.le.trans (le_of_not_gt ht)
      have hr : rho p.val < s := lt_of_not_ge (fun h => hh ⟨le_of_not_gt ht,h⟩)
      rw [rho_on_sphere] at hr
      have hx := Input1Case2Quotient.horizontal_sq p
      have ht1 : tau p ≤ 1 := by nlinarith [sq_nonneg ‖Input1Case2Quotient.horizontal p.val‖]
      have hkz := hkzero (tau p) (by nlinarith [mul_nonneg hτ (sub_nonneg.mpr ht1)])
      simp [hkz.1,hkz.2]
  have hest := Input1PuncturedEnergy.estimate l G hG hom hPDE θ hθ e s he hs
    (fun t ht => by simp [θ,chi_zero he ht]) mask
  apply hest.trans
  let g := fun p : Sphere => G p.val
  have ha := error_integrable (chi e) (chi_smooth e) g gint
  have hb := error_integrable κ hκ g gint
  have hcomp := integral_mono (error_integrable θ hθ g gint) ((ha.add hb).const_mul (2:ℝ))
    (product_error (chi e) κ (chi_smooth e) hκ
      (fun t => ⟨(abs_of_nonneg (chi_nonneg e t)).le.trans (chi_le_one e t),hk t⟩) g)
  simpa only [Pi.add_apply,integral_const_mul,integral_add ha hb] using hcomp

end Input1TwoCutoffs
#print axioms Input1TwoCutoffs.with_cap
