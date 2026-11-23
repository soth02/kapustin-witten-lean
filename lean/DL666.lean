import Main666
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
namespace Harm666
open Inner650

#check @ContDiffAt.isSymmSndFDerivAt
#check @HasFDerivAt.clm_apply

lemma D_smooth1 : ContDiffOn ℝ ⊤ (fderiv ℝ gamma) {w : E | w ≠ 0} := smooth_fderiv _ gamma_smooth
lemma D_smooth2 : ContDiffOn ℝ ⊤ (fderiv ℝ (fderiv ℝ gamma)) {w : E | w ≠ 0} := smooth_fderiv _ D_smooth1

lemma hasD {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (m : E → G)
    (hm : ContDiffOn ℝ ⊤ m {w : E | w ≠ 0}) (w : E) (hw : w ≠ 0) : HasFDerivAt m (fderiv ℝ m w) w :=
  ((hm.contDiffAt (isOpen_ne.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt

lemma symm_at {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (m : E → G)
    (hm : ContDiffOn ℝ ⊤ m {w : E | w ≠ 0}) (w : E) (hw : w ≠ 0) (u v : E) :
    fderiv ℝ (fderiv ℝ m) w u v = fderiv ℝ (fderiv ℝ m) w v u :=
  (hm.contDiffAt (isOpen_ne.mem_nhds hw)).isSymmSndFDerivAt (by simp) u v

lemma stepA (i : Fin 3) (w : E) (hw : w ≠ 0) :
    fderiv ℝ (kk i) w = fderiv ℝ (fderiv ℝ gamma) w (axis i) := by
  have h := (hasD _ D_smooth1 w hw).clm_apply (hasFDerivAt_const (axis i) w)
  have h' : fderiv ℝ (kk i) w = (fderiv ℝ (fderiv ℝ gamma) w).flip (axis i) := by
    rw [show kk i = fun y => fderiv ℝ gamma y (axis i) from rfl, h.fderiv]; simp
  rw [h']; ext v; simp [symm_at gamma gamma_smooth w hw v (axis i)]

theorem doubleLayerHarmonic : DoubleLayerHarmonic := by
  intro i w hw
  set a := axis i
  have hB : fderiv ℝ (fderiv ℝ (kk i)) w = fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ gamma) y a) w := by
    apply Filter.EventuallyEq.fderiv_eq
    exact Filter.eventually_of_mem (isOpen_ne.mem_nhds hw) (fun y hy => stepA i y hy)
  have h3 := (hasD _ D_smooth2 w hw).clm_apply (hasFDerivAt_const a w)
  have hC : ∀ j : Fin 3, fderiv ℝ (fderiv ℝ (kk i)) w (KWP7Ball459.axis j) (KWP7Ball459.axis j) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ gamma)) w a (KWP7Ball459.axis j) (KWP7Ball459.axis j) := by
    intro j
    rw [hB, h3.fderiv]; simp
    rw [symm_at (fderiv ℝ gamma) D_smooth1 w hw]
  unfold KWP7Ball459.lap
  simp_rw [hC]
  -- evaluation functional
  let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := ∑ j : Fin 3,
    (ContinuousLinearMap.apply ℝ ℝ (KWP7Ball459.axis j)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (KWP7Ball459.axis j))
  have hev : ∀ T : E →L[ℝ] E →L[ℝ] ℝ, ev T = ∑ j : Fin 3, T (KWP7Ball459.axis j) (KWP7Ball459.axis j) := by
    intro T; simp [ev]
  have hd := ev.hasFDerivAt.comp w (hasD _ D_smooth2 w hw)
  have hz : (fun y => ev (fderiv ℝ (fderiv ℝ gamma) y)) =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hw) (fun y hy => by
      show ev (fderiv ℝ (fderiv ℝ gamma) y) = 0
      rw [hev]; exact gamma_lap_zero y hy)
  have h0 : ev.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ gamma)) w) = 0 := by
    rw [← hd.fderiv]
    rw [show (ev ∘ fderiv ℝ (fderiv ℝ gamma)) = fun y => ev (fderiv ℝ (fderiv ℝ gamma) y) from rfl,
      hz.fderiv_eq]
    simp
  have := congrArg (fun T : E →L[ℝ] ℝ => T a) h0
  simpa [hev] using this

theorem harmInterior663 : HarmInterior663 := harmInterior_of_dl doubleLayerHarmonic
end Harm666
