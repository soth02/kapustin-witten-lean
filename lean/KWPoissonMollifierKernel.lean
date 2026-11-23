import KWPoissonWeakDirichlet
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

noncomputable section
open Set Filter Metric MeasureTheory ContinuousLinearMap KWCoordinateLaplacian KWRLap453 KWBoxLinear
open scoped Topology ContDiff Convolution
namespace KWPoissonMollification

theorem volume_haar : (volume : Measure Point).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure
  infer_instance

local instance : (volume : Measure Point).IsAddHaarMeasure := volume_haar

noncomputable def smooth (f k : Point → ℝ) : Point → ℝ := f ⋆[lsmul ℝ ℝ, volume] k

theorem smooth_contDiff {f k : Point → ℝ} (hf : LocallyIntegrable f volume)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) : ContDiff ℝ ∞ (smooth f k) :=
  hc.contDiff_convolution_right _ hf hk

open KWScalarBox

private theorem first_smooth {k : Point → ℝ} (hk : ContDiff ℝ ∞ k) (e : Point) :
    ContDiff ℝ ∞ (first e k) :=
  (hk.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem twice {k : Point → ℝ} (hk : ContDiff ℝ ∞ k) (e : Point) (x : Point) :
    first e (first e k) x = second e k x := by
  unfold first second
  rw [fderiv_clm_apply ((hk.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    (differentiableAt_const e)]
  simp

private theorem first_convolution {f k : Point → ℝ} (hf : LocallyIntegrable f volume)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (e : Point) :
    first e (smooth f k) = smooth f (first e k) := by
  funext p
  unfold first smooth
  rw [(hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf (hk.of_le (by simp)) p).fderiv]
  exact convolution_precompR_apply (lsmul ℝ ℝ) hf (hc.fderiv ℝ) (hk.continuous_fderiv (by simp)) p e

private theorem second_convolution {f k : Point → ℝ} (hf : LocallyIntegrable f volume)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (e : Point) (x : Point) :
    second e (smooth f k) x = smooth f (second e k) x := by
  rw [← twice (smooth_contDiff hf hk hc), first_convolution hf hk hc,
    first_convolution hf (first_smooth hk e) (hc.fderiv_apply ℝ e),funext (twice hk e)]

private theorem second_integrable {f k : Point → ℝ} (hf : LocallyIntegrable f volume)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (e : Point) (x : Point) :
    Integrable (fun t => f t * second e k (x-t)) := by
  rw [← funext (twice hk e)]
  exact ((hc.fderiv_apply ℝ e).fderiv_apply ℝ e).convolutionExists_right (lsmul ℝ ℝ)
    hf (first_smooth (first_smooth hk e) e).continuous x

theorem lap_smooth {f k : Point → ℝ} (hf : LocallyIntegrable f volume)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (x : Point) :
    classicalLap (smooth f k) x = ∫ t, f t * classicalLap k (x - t) := by
  let e : Point := (1,0,0)
  let j : Point := (0,1,0)
  let l : Point := (0,0,1)
  change second e (smooth f k) x + second j (smooth f k) x + second l (smooth f k) x =
    ∫ t, f t * (second e k (x-t) + second j k (x-t) + second l k (x-t))
  rw [second_convolution hf hk hc e x,second_convolution hf hk hc j x,second_convolution hf hk hc l x]
  simp only [smooth, convolution_def, lsmul_apply, smul_eq_mul, mul_add]
  have hej : Integrable (fun t => f t * second e k (x-t) + f t * second j k (x-t)) :=
    (second_integrable hf hk hc e x).add (second_integrable hf hk hc j x)
  rw [integral_add hej (second_integrable hf hk hc l x),
    integral_add (second_integrable hf hk hc e x) (second_integrable hf hk hc j x)]

private theorem reflected_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : Point → F} (hk : Differentiable ℝ k) (x y : Point) :
    fderiv ℝ (fun t => k (x-t)) y = -fderiv ℝ k (x-y) := by
  have h := ((hk (x-y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)).fderiv
  rw [show (fun t => k (x-t)) = k ∘ (fun t => x-t) from rfl,h]
  apply ContinuousLinearMap.ext
  intro z
  simp

theorem lap_reflected {k : Point → ℝ} (hk : ContDiff ℝ ∞ k) (x t : Point) :
    classicalLap (fun a => k (x-a)) t = classicalLap k (x-t) := by
  have d : fderiv ℝ (fun a => k (x-a)) = fun a => -fderiv ℝ k (x-a) :=
    funext (reflected_derivative (hk.differentiable (by simp)) x)
  have hdk : Differentiable ℝ (fderiv ℝ k) := (hk.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  simp only [classicalLap,d,fderiv_neg,reflected_derivative hdk,neg_neg]

end KWPoissonMollification
