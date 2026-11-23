import WeakKernelPairing
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace KWScalarWeakSobolev
open KWTargetPerturbation KWTargetEnergy KWA3CoreIBP KWDiracKernel
open KWA3SmoothCoreTools MeasureTheory Set Filter
open scoped ContDiff ENNReal NNReal Topology

def sobolevC : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume:Measure Point) 2

theorem scalar_fderiv_norm (f : Point→ℝ) (p : Point)
    (hf : DifferentiableAt ℝ f p) :
    ‖fderiv ℝ f p‖≤∑i : Fin 4,‖D f i p‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _=>norm_nonneg _)
  intro z
  have hz : z=∑i : Fin 4,z i • coordinateVector i := by
    ext j
    simp [coordinateVector,Finset.sum_apply,Pi.single_apply]
  have hD (i : Fin 4) : fderiv ℝ f p (coordinateVector i)=D f i p :=
    (coordDeriv_eq_fderiv_at f p i hf).symm
  calc
    ‖fderiv ℝ f p z‖=‖∑i : Fin 4,z i*D f i p‖ := by
      conv_lhs => rw [hz]
      simp only [map_sum,map_smul,hD,smul_eq_mul]
    _≤∑i : Fin 4,‖z i‖*‖D f i p‖ := by
      simpa only [norm_mul] using norm_sum_le (Finset.univ) (fun i=>z i*D f i p)
    _≤∑i : Fin 4,‖z‖*‖D f i p‖ :=
      Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (norm_le_pi_norm z i) (norm_nonneg _)
    _=(∑i : Fin 4,‖D f i p‖)*‖z‖ := by rw [←Finset.mul_sum];ring

theorem scalar_smooth_sobolev (f : Point→ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    eLpNorm f 4 volume≤(sobolevC:ℝ≥0∞)*(∑i : Fin 4,eLpNorm (D f i) 2 volume) := by
  have hs := eLpNorm_le_eLpNorm_fderiv_of_eq (volume:Measure Point)
    (hf.of_le (by simp):ContDiff ℝ 1 f) hc
    (p:=2) (p':=4) (by norm_num) (by simp [Point,KWStaticKWDerivatives.Point])
    (by norm_num [Point,KWStaticKWDerivatives.Point])
  have hd : eLpNorm (fderiv ℝ f) 2 volume≤
      eLpNorm (fun p=>∑i : Fin 4,‖D f i p‖) 2 volume := by
    apply eLpNorm_mono
    intro p
    simpa only [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _=>norm_nonneg _)] using
      scalar_fderiv_norm f p (hf.differentiable (by simp) p)
  have ht : eLpNorm (fun p=>∑i : Fin 4,‖D f i p‖) 2 volume≤
      ∑i : Fin 4,eLpNorm (D f i) 2 volume := by
    simpa only [Finset.sum_apply,eLpNorm_norm] using
      (eLpNorm_sum_le (μ:=volume) (p:=2) (s:=Finset.univ)
        (f:=fun i : Fin 4=>fun p=>‖D f i p‖)
        (fun i _=>(D_smooth f hf i).continuous.norm.aestronglyMeasurable) (by norm_num : (1:ℝ≥0∞)≤2))
  exact hs.trans (mul_le_mul_left' (hd.trans ht) _)

end KWScalarWeakSobolev
