import Gradient482
import Residual482
set_option autoImplicit false
noncomputable section
namespace KWIdent490
open KWIdent482 KWCoordinateLaplacian KWNamed454 KWP7Ball459
open scoped Topology

theorem equiv_symm (q : Point) : coordEquiv.symm q = vec q := rfl

theorem second_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (c : ℝ → E) (v : E) (t : ℝ)
    (hc : ∀ s, HasDerivAt c v s) (hg : ContDiffAt ℝ 2 g (c t)) :
    deriv (deriv (g ∘ c)) t = (fderiv ℝ (fderiv ℝ g) (c t)) v v := by
  have he : deriv (g ∘ c) =ᶠ[𝓝 t] (fun s => fderiv ℝ g (c s) v) := by
    filter_upwards [(hc t).continuousAt.tendsto.eventually (hg.eventually (by norm_num))] with s hs
    exact (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hc s) |>.deriv
  have hd : DifferentiableAt ℝ (fderiv ℝ g) (c t) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hh := (hd.hasFDerivAt.comp_hasDerivAt t (hc t)).clm_apply (hasDerivAt_const t v)
  simpa using (hh.congr_of_eventuallyEq he).deriv

theorem lap_ident (f : Point → ℝ) (q : Point) (U : Set Point)
    (hU : IsOpen U) (hq : q ∈ U) (hf : ContDiffOn ℝ 2 f U) :
    lap (f ∘ coords) (vec q) = laplacian f q := by
  have ht : ContDiffAt Real 2 f (coords (vec q)) := by
    simpa only [coords_vec] using hf.contDiffAt (hU.mem_nhds hq)
  have hg : ContDiffAt ℝ 2 (f ∘ coords) (vec q) :=
    ht.comp (vec q) coords.contDiff.contDiffAt
  have hx := second_curve (f ∘ coords) (fun t => coordEquiv.symm (t,q.2.1,q.2.2))
    (axis 0) q.1 (fun t => by
      convert coordEquiv.symm.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (q.2.1,q.2.2))) using 1
      ext i; fin_cases i <;> simp [equiv_symm, axis, vec]) hg
  have hw := second_curve (f ∘ coords) (fun t => coordEquiv.symm (q.1,t,q.2.2))
    (axis 1) q.2.1 (fun t => by
      convert coordEquiv.symm.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t q.1).prodMk
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t q.2.2))) using 1
      ext i; fin_cases i <;> simp [equiv_symm, axis, vec]) hg
  have hy := second_curve (f ∘ coords) (fun t => coordEquiv.symm (q.1,q.2.1,t))
    (axis 2) q.2.2 (fun t => by
      convert coordEquiv.symm.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t q.1).prodMk
          ((hasDerivAt_const t q.2.1).prodMk (hasDerivAt_id t))) using 1
      ext i; fin_cases i <;> simp [equiv_symm, axis, vec]) hg
  change deriv (deriv (xSlice f q)) q.1 = _ at hx
  change deriv (deriv (wSlice f q)) q.2.1 = _ at hw
  change deriv (deriv (ySlice f q)) q.2.2 = _ at hy
  simp only [equiv_symm, Prod.mk.eta] at hx hw hy
  simp only [lap, laplacian, Fin.sum_univ_three, hx, hw, hy]
end KWIdent490
