import Input1Case1Divergence
import SourceChecks717
set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717 Input1StepACutoff Input1Case1Current
open scoped ContDiff
noncomputable section
namespace Input1Case1ModelDivergence

/-- The scalar alpha is the third component of the original third Higgs field. -/
theorem weight_eq (p : Sphere) (hp : 0 < tau p) :
    weight (tau p) = -2 * modelHiggs p.val 2 2 := by
  have hq := modelQ_on_sphere p
  have hsum : p.val 0 ^ 2 + p.val 1 ^ 2 + 4 * p.val 2 ^ 2 = 1 + 3 * tau p ^ 2 := by
    unfold modelQ Q2 tau at hq
    unfold tau
    nlinarith
  have hden : 0 < 3+(tau p)^2 := by positivity
  have hqpos := Q2_pos p
  change weight (tau p) = -2 * (-( (p.val 0 ^ 2 + p.val 1 ^ 2 + 4 * p.val 2 ^ 2) /
    (2*tau p*modelQ p.val)) * (sigma 2) 2)
  rw [hsum, modelQ_on_sphere, show sigma 2 2 = 1 by simp [sigma], mul_one]
  unfold weight
  field_simp [hp.ne', hden.ne', hqpos.ne']
  unfold Q2
  ring

theorem compact_test_of_model_div (lambda : ℝ) (u v : Space → ℂ)
    (hs : ContDiffOn ℝ ∞ (fun x => current (u x) (v x)) {x : Space | 0 < x 2})
    (hom : ∀ c : ℝ, 0 < c → ∀ x : Space, 0 < x 2 →
      current (u (c • x)) (v (c • x)) = c ^ (-2*lambda) • current (u x) (v x))
    (hdiv : ∀ x : Space, 0 < x 2 →
      Input1Case1Divergence.ambientDiv (fun y => current (u y) (v y)) x =
        -4 * modelHiggs x 2 2 * mass (u x) (v x)) (e : ℝ) (he : 0 < e) :
    (∫ p : Sphere, chi e (tau p) * bulk lambda p (u p.val) (v p.val) ∂area) =
      -(1/2 : ℝ) * ∫ p : Sphere, deriv (chi e) (tau p) * normal p (u p.val) (v p.val) ∂area := by
  apply Input1Case1Divergence.compact_test lambda u v hs hom _ e he
  intro p hp
  rw [hdiv p.val hp, weight_eq p hp]
  ring

end Input1Case1ModelDivergence
#print axioms Input1Case1ModelDivergence.compact_test_of_model_div
