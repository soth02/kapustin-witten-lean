import Input2AngularGraphTests
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Support
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff
set_option autoImplicit false
noncomputable section
namespace Input2AngularGraph

def size (T : Op) (v : T.closure.domain) : ℝ := ‖(v:K)‖+‖T.closure v‖

theorem core_action (T : Op) (w : T.domain) : T.closure (⟨w,T.le_closure.1 w.2⟩ : T.closure.domain)=T w :=
  (T.le_closure.2 rfl).symm

theorem scalar_bounds (ρ : ℝ) (φ : ℝ→ℂ) (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hS : tsupport φ⊆Ioo 0 ρ) :
    ∃ D : ℝ, 0≤D ∧ ∀ R : ℝ, ‖deriv φ R‖≤D ∧ ‖φ R/(R:ℂ)‖≤D ∧ ‖φ R‖≤D := by
  have hdiv : ContinuousOn (fun R : ℝ => φ R/(R:ℂ)) (tsupport φ) :=
    hp.continuous.continuousOn.div Complex.continuous_ofReal.continuousOn
      (fun R h => Complex.ofReal_ne_zero.mpr (hS h).1.ne')
  obtain ⟨a,ha⟩ := hc.exists_bound_of_continuousOn ((hp.continuous_deriv (by simp)).continuousOn)
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn hdiv
  obtain ⟨c,hd⟩ := hc.exists_bound_of_continuousOn hp.continuous.continuousOn
  let D := max 0 (max a (max b c))
  have h0 : 0≤D := le_max_left ..
  refine ⟨D,h0,fun R => ?_⟩
  by_cases h : R∈tsupport φ
  · exact ⟨(ha R h).trans ((le_max_left ..).trans (le_max_right ..)),
      (hb R h).trans (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)),
      (hd R h).trans (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..))⟩
  · have hφ : φ R=0 := by by_contra hz;exact h (subset_closure hz)
    have hdφ : deriv φ R=0 := by by_contra hz;exact h (support_deriv_subset hz)
    simpa only [hφ,hdφ,zero_div,norm_zero] using (show 0≤D ∧ 0≤D ∧ 0≤D from ⟨h0,h0,h0⟩)

/-- Pairings continuous for the graph norm pass to the minimal domain including
integrability. The only pointwise estimate is required on the original source interval. -/
theorem paired_limit (T : Op) (ρ : ℝ) (μ := (volume : Measure ℝ).restrict (Ioo 0 ρ))
    (F : T.closure.domain → ℝ → ℂ) (A : ℝ→ℝ) (hA : Integrable A μ)
    (hsize : ∀ w, ∀ᵐ R ∂μ, ‖F w R‖≤size T w*A R)
    (v : T.closure.domain) (w : ℕ→T.closure.domain)
    (hs : Tendsto (fun n => size T (w n)) atTop (𝓝 (size T v)))
    (hp : ∀ᵐ R ∂μ, Tendsto (fun n => F (w n) R) atTop (𝓝 (F v R)))
    (hw : ∀ n, Integrable (F (w n)) μ) :
    Integrable (F v) μ ∧ Tendsto (fun n => ∫ R,F (w n) R ∂μ) atTop (𝓝 (∫ R,F v R ∂μ)) := by
  have hfinite := (hA.const_mul (size T v)).mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hw n).aestronglyMeasurable) hp) (hsize v)
  refine ⟨hfinite,?_⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun R => (size T v+1)*|A R|)
    (.of_forall (fun n => (hw n).aestronglyMeasurable)) _ ((hA.abs).const_mul _) hp
  filter_upwards [(tendsto_order.mp hs).2 (size T v+1) (by linarith)] with n hn
  filter_upwards [hsize (w n)] with R hR
  exact hR.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_right hn.le (abs_nonneg _)))

end Input2AngularGraph
