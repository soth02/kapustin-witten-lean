import Input3EntireFarMoments
import Input3WeightedNearFactors
open KWTargetPerturbation KWMW268 Input3PhysicalKernel Input3Shell Input3WeightedNear
open MWLitSmoothCutoffAdmissibility1197 MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace Input3WeightedMotion

noncomputable def farRow (μ : ℝ) (ζ : ℝ → ℝ) (i : Fin 5) (p q : Point) := factor μ p q • far ζ i p q

def middle (p : Point) : Set Point := {q | p 3 ≤ 2*q 3 ∧ q 3≤2*p 3 ∧ q 3≤3}

theorem measurable_middle (p : Point) : MeasurableSet (middle p) :=
  (measurableSet_le measurable_const (measurable_const.mul (measurable_pi_apply (3:Fin 4)))).inter
    ((measurableSet_le (measurable_pi_apply _) measurable_const).inter (measurableSet_le (measurable_pi_apply _) measurable_const))

theorem far_measurable {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5) (p : Point) :
    Measurable (far ζ i p) :=
  (measurable_const.sub (hζ.1.continuous.measurable.comp ((Input3FarCutoff.continuous_radius p).measurable.div_const _))).smul (Input3ExteriorPhysical.measurable i p)

theorem measurable_weighted {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (μ : ℝ) (i : Fin 5) (p : Point) :
    Measurable (farRow μ ζ i p) := by
  have h : Measurable (factor μ p) :=
    (((rS_contDiff (n:=1)).continuous.measurable.comp (measurable_pi_apply (3:Fin 4))).div_const _).pow_const _
  exact h.smul (far_measurable hζ i p)

theorem middle_point {C μ : ℝ} (hC : 0<C)
    (HC : ∀ μ y s : ℝ, -1≤μ → μ≤1 → 0<y → y≤3 → 0<s → s≤3 → y/2≤s →
      |(rS s/rS y)^μ-1| ≤ C*(|s-y|/y))
    (hm : -1≤μ) (hm' : μ≤1) (ζ : ℝ → ℝ) (i : Fin 5) {p p' q : Point}
    (hp : p∈KWMW272.Slab) (hp' : p'∈KWMW272.Slab) (hq : q∈KWMW272.Slab)
    (hy3 : p 3≤3) (hz3 : p' 3≤3) (hM : q∈middle p) (hc : rT p p'≤(1/1024)*p 3) :
    ‖farRow μ ζ i p q-farRow μ ζ i p' q‖ ≤
      6*‖far ζ i p q-far ζ i p' q‖ + (12*C*(rT p p'/p 3))*‖far ζ i p' q‖ := by
  let w := factor μ p q
  let z := factor μ p' q
  let P := far ζ i p q
  let Q := far ζ i p' q
  let δ := rT p p'
  let d := δ / p 3
  have hδ : 0≤δ := Real.sqrt_nonneg _
  have hd : 0≤d := div_nonneg hδ hp.1.le
  have hc1 := (radius_coords p p').2
  obtain ⟨hlo,hhi⟩ := abs_le.mp (hc1.trans hc)
  have H := factor_bound hm hm' hp hq hy3 hM.2.2 hM.1 hM.2.1
  have hfac := HC μ (p' 3) (p 3) hm hm' hp'.1 hz3 hp.1 hy3 (by linarith [hp.1])
  have hscale : |p 3-p' 3|/p' 3 ≤ 2*d := by
    apply (div_le_div_of_nonneg_right hc1 hp'.1.le).trans
    dsimp only [d];rw [show 2*(δ/p 3)=2*δ/p 3 by ring]
    apply (div_le_div_iff₀ hp'.1 hp.1).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (show p 3≤2*p' 3 by linarith [hp.1]) hδ]
  have he : w-z = -(factor μ p' p-1)*w := by
    dsimp only [w,z];rw [factor_mul μ hp' hp hq];ring
  have hdiff : |w-z| ≤ 12*C*d := by
    rw [he,abs_mul,abs_neg]
    exact (mul_le_mul (hfac.trans (mul_le_mul_of_nonneg_left hscale hC.le)) H (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have he' : w • P-z • Q = w • (P-Q)+(w-z) • Q := by
    rw [smul_sub w P Q,sub_smul w z Q];abel
  change ‖w • P-z • Q‖ ≤ 6*‖P-Q‖+(12*C*d)*‖Q‖
  rw [he']
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_smul_le w (P-Q)) (norm_smul_le (w-z) Q)).trans
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right H (norm_nonneg _)) (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))

end Input3WeightedMotion
