import Calculus534
import Norm534
set_option autoImplicit false
noncomputable section
namespace KWS4S5R4
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511 KWRepair528
open scoped ContDiff Topology ENNReal

theorem step3Composition : KWS4S5R3.Step3Composition := by
  intro a R hR _hH C D hC hD
  obtain ⟨F, H, hF, hH, hf, hh⟩ := coefficient_bounds a hR.le
  let E := Real.exp (2*C)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨F*E + (F*(2*E*D)+E*H), ?_⟩
  intro u g hu hsup hhold heq
  have hexp : ∀ p ∈ eBall a R, |Real.exp (-2*u p)| ≤ E := by
    intro p hp
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp (hsup p hp)).1
    linarith
  have hexph : ∀ p ∈ eBall a R, ∀ q ∈ eBall a R,
      |Real.exp (-2*u p)-Real.exp (-2*u q)| ≤
        (2*E*D)*(Real.sqrt (sqDist p q)) ^ (1/4 : ℝ) := by
    intro p hp q hq
    have h := (expLip hC (hsup p hp) (hsup q hq)).trans
      (mul_le_mul_of_nonneg_left (hhold p hp q hq) (by positivity : 0 ≤ 2*Real.exp (2*C)))
    simpa only [E, mul_assoc] using h
  have hneg : ∀ p ∈ eBall a R, |-coefficient p| ≤ F := by
    intro p hp; simpa only [abs_neg] using hf p hp
  have hnegh : ∀ p ∈ eBall a R, ∀ q ∈ eBall a R,
      |-coefficient p-(-coefficient q)| ≤ H*(Real.sqrt (sqDist p q)) ^ (1/4 : ℝ) := by
    intro p hp q hq
    simpa only [neg_sub_neg, abs_sub_comm] using hh p hp q hq
  have hproduct := holderMul hF hE hneg hexp hnegh hexph
  have hgcont : ContinuousOn g (eBall a R) := by
    have hc := coefficient_global_smooth.continuous.continuousOn.neg.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hu :
        ContinuousOn (fun p => (-2:ℝ)*u p) (eBall a R)))
    apply hc.congr
    intro p hp
    exact heq p hp
  apply chNorm_zero_of_bounds (mul_nonneg hF hE) (by positivity) hgcont
  · intro p hp
    rw [heq p hp, abs_mul, abs_neg]
    exact mul_le_mul (hf p hp) (hexp p hp) (abs_nonneg _) hF
  · intro p hp q hq
    rw [heq p hp, heq q hq]
    exact hproduct p hp q hq

theorem s4s5Uniform : KWJoin515.S4S5Uniform :=
  KWS4S5R3.s4s5Uniform_of_step3 step3Composition

theorem e1Lean_of_imports_r4
    (h1 : E1Bdd480) (ha : E2a480) (hb : E2b480) (hc : E2c480)
    (hex : KWLimit513.C2Extraction) (happ : KWMollify512.C2Approximation) : E1Lean :=
  KWS4S5R3.e1Lean_of_step3 step3Composition h1 ha hb hc hex happ
end KWS4S5R4
