import KWPoissonLocalGain
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

noncomputable section
open Filter Set Metric KWCoordinateLaplacian KWRLap453 KWPoisson
open scoped ContDiff Topology
namespace KWInteriorRegularity

/-- A local interior derivative estimate on the three physical coordinate axes. -/
def GradientEstimate : Prop := ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (f : Point → ℝ) (x : Point) (a b : ℝ), ContDiff ℝ 2 f → 0 ≤ a → 0 ≤ b →
    (∀ p ∈ closedBall x r, |f p| ≤ a) → (∀ p ∈ closedBall x r, |classicalLap f p| ≤ b) →
      ‖fderiv ℝ f x‖ ≤ C*(a+b)

/-- Simultaneous interior approximation of a field and its distributional Laplacian. -/
def Approximates (q : Point) (R : ℝ) (u g : Point → ℝ) : Prop :=
  ∃ F : ℕ → Point → ℝ, (∀ n, ContDiff ℝ ∞ (F n)) ∧
    TendstoUniformlyOn F u atTop (closedBall q R) ∧
    TendstoUniformlyOn (fun n => classicalLap (F n)) g atTop (closedBall q R)

private theorem lap_sub {f g : Point → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Point) :
    classicalLap (fun z => f z-g z) x = classicalLap f x-classicalLap g x := by
  have e : (fun z => f z-g z) = fun z => f z+(-1)*g z := by funext z; ring
  rw [e,lap_add hf (contDiff_const.mul hg),lap_scale hg]; ring

theorem c1_of_approximation (est : GradientEstimate) {q : Point} {R : ℝ} (hR : 0 < R)
    {u g : Point → ℝ} (approx : Approximates q R u g) :
    ContDiffOn ℝ 1 u (ball q (R/2)) := by
  classical
  obtain ⟨F,smooth,conv,lap⟩ := approx
  let r := R/2
  have hr : 0 < r := half_pos hR
  let B := ball q r
  have inside {x : Point} (hx : x ∈ B) : closedBall x r ⊆ closedBall q R := by
    intro y hy
    exact (dist_triangle y x q).trans (by
      have e := mem_ball.mp hx
      have e' := mem_closedBall.mp hy
      dsimp [r] at e e'
      linarith)
  obtain ⟨C,hC,E⟩ := est r hr
  let D (n : ℕ) := fderiv ℝ (F n)
  have dC : UniformCauchySeqOn D atTop B := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε he
    let δ := ε/(4*(C+1))
    have hδ : 0 < δ := div_pos he (by positivity)
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp conv.uniformCauchySeqOn δ hδ
    obtain ⟨M,hM⟩ := Metric.uniformCauchySeqOn_iff.mp lap.uniformCauchySeqOn δ hδ
    refine ⟨max N M,fun i hi j hj x hx => ?_⟩
    have hiN := (le_max_left N M).trans hi
    have hjN := (le_max_left N M).trans hj
    have hiM := (le_max_right N M).trans hi
    have hjM := (le_max_right N M).trans hj
    have h2 (n : ℕ) := (smooth n).of_le two_le_infty
    have bound := E (fun z => F i z-F j z) x δ δ ((h2 i).sub (h2 j)) hδ.le hδ.le
      (fun y hy => (hN i hiN j hjN y (inside hx hy)).le)
      (fun y hy => by rw [lap_sub (h2 i) (h2 j)]; exact (hM i hiM j hjM y (inside hx hy)).le)
    have subder := ((((smooth i).differentiable (by simp) x).hasFDerivAt).sub (((smooth j).differentiable (by simp) x).hasFDerivAt)).fderiv
    rw [subder] at bound
    rw [dist_eq_norm]
    have hid : δ*(4*(C+1)) = ε := div_mul_cancel₀ _ (by positivity)
    exact bound.trans_lt (by nlinarith)
  let G (x : Point) : Point →L[ℝ] ℝ := if hx : x ∈ B then
    (cauchySeq_tendsto_of_complete (dC.cauchySeq hx)).choose else 0
  have lim : TendstoUniformlyOn D G atTop B := by
    apply dC.tendstoUniformlyOn_of_tendsto
    intro x hx
    simpa only [G,dif_pos hx] using (cauchySeq_tendsto_of_complete (dC.cauchySeq hx)).choose_spec
  have cont : ContinuousOn G B := lim.continuousOn (Eventually.of_forall fun n =>
    ((smooth n).continuous_fderiv (by simp)).continuousOn)
  have openB : IsOpen B := isOpen_ball
  have der (x : Point) (hx : x ∈ B) : HasFDerivAt u (G x) x :=
    hasFDerivAt_of_tendstoUniformlyOn openB lim
      (fun n y _ => ((smooth n).differentiable (by simp) y).hasFDerivAt)
      (fun y hy => conv.tendsto_at (inside hy (mem_closedBall_self hr.le))) hx
  change ContDiffOn ℝ (0+1) u B
  apply (contDiffOn_succ_iff_fderiv_of_isOpen openB).mpr
  refine ⟨fun x hx => (der x hx).differentiableAt.differentiableWithinAt,by simp,contDiffOn_zero.mpr ?_⟩
  exact cont.congr (fun x hx => (der x hx).fderiv)

end KWInteriorRegularity
