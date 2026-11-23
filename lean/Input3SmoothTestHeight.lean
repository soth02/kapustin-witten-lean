import Input3SmoothTestJets
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option autoImplicit false
open MeasureTheory Set Filter Input3PeriodicCubeFTC CubeOrthogonality1160
open scoped ContDiff Topology
namespace Input3SmoothPeriodicTests

theorem hasDerivAt_height (F : Family) (hF : ContDiff ℝ ∞ F) (y : ℝ) (r : Space) :
    HasDerivAt (fun z : ℝ => F (z,r)) (heightDerivative F (y,r)) y :=
  ((hF.differentiable (by simp) (y,r)).hasFDerivAt).comp_hasDerivAt
    (f := fun z : ℝ => (z,r)) y ((hasDerivAt_id y).prodMk (hasDerivAt_const y r))

theorem coefficient_hasDerivAt (F : Family) (hF : ContDiff ℝ ∞ F) (n : Lattice) (y : ℝ) :
    HasDerivAt (fun z : ℝ => coefficient (fun r => F (z,r)) n)
      (coefficient (fun r => heightDerivative F (y,r)) n) y := by
  let μ := volume.restrict (Q 3)
  let K := Icc (y-1) (y+1) ×ˢ univ.pi (fun _ : Fin 3 => Icc (-3:ℝ) 3)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi (fun _ => isCompact_Icc))
  let G := heightDerivative F
  have hG : Continuous G := (smooth_height hF).continuous
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  have hp (s : ℝ) : Continuous (fun r : Space => phase 3 n r * F (s,r)) :=
    (continuous_phase 3 n).mul (hF.continuous.comp (continuous_const.prodMk continuous_id))
  have hq (s : ℝ) : Continuous (fun r : Space => phase 3 n r * G (s,r)) :=
    (continuous_phase 3 n).mul (hG.comp (continuous_const.prodMk continuous_id))
  have hb : ∀ᵐ r ∂μ, ∀ z ∈ Metric.ball y 1, ‖phase 3 n r * G (z,r)‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Q 3)] with r hr
    intro z hz
    rw [Real.ball_eq_Ioo] at hz
    rw [norm_mul,phase_norm,one_mul]
    exact hC (z,r) ⟨⟨hz.1.le,hz.2.le⟩,Q_subset 3 hr⟩
  haveI : IsFiniteMeasure μ := ⟨by simpa [μ] using finite_cube⟩
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s r => phase 3 n r * F (s,r)) (F' := fun s r => phase 3 n r * G (s,r))
    (μ := μ) (bound := fun _ => C) (x₀ := y) (by norm_num : (0:ℝ) < 1)
    (Eventually.of_forall (fun s => (hp s).aestronglyMeasurable))
    (integrableOn_Q_of_continuous 3 (hp y)) (hq y).aestronglyMeasurable hb (integrable_const C)
    (Eventually.of_forall (fun r z _ => (hasDerivAt_height F hF z r).const_mul (phase 3 n r)))
  exact hd.2.const_mul (1/216:ℂ)

theorem coefficient_contDiff_one (F : Family) (hF : ContDiff ℝ ∞ F) (n : Lattice) :
    ContDiff ℝ 1 (fun y => coefficient (fun x => F (y,x)) n) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun y => (coefficient_hasDerivAt F hF n y).differentiableAt,?_⟩
  have hd : deriv (fun z => coefficient (fun r => F (z,r)) n) =
      (fun y => coefficient (fun r => heightDerivative F (y,r)) n) :=
    funext fun y => (coefficient_hasDerivAt F hF n y).deriv
  rw [hd]
  exact continuous_iff_continuousAt.mpr (fun y =>
    (coefficient_hasDerivAt _ (smooth_height hF) n y).continuousAt)

end Input3SmoothPeriodicTests
