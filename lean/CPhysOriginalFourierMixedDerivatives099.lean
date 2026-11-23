import CPhysOriginalFourierJointInterior093
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option autoImplicit false
open scoped Topology ContDiff
open Filter

namespace CPhysOriginalFourierMixedDerivatives099

private theorem height_slice_deriv (F : ℝ × ℝ → ℂ) (t h : ℝ)
    (hF : DifferentiableAt ℝ F (t, h)) :
    deriv (fun x : ℝ => F (t, x)) h = fderiv ℝ F (t, h) (0, 1) := by
  have hc : HasDerivAt (fun x : ℝ => (t, x)) (0, 1) h :=
    (hasDerivAt_const h t).prodMk (hasDerivAt_id h)
  exact (hF.hasFDerivAt.comp_hasDerivAt h hc).deriv

private theorem radial_slice_deriv (F : ℝ × ℝ → ℂ) (t h : ℝ)
    (hF : DifferentiableAt ℝ F (t, h)) :
    deriv (fun u : ℝ => F (u, h)) t = fderiv ℝ F (t, h) (1, 0) := by
  have hc : HasDerivAt (fun u : ℝ => (u, h)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t h)
  exact (hF.hasFDerivAt.comp_hasDerivAt t hc).deriv

private theorem mixed_from_chart (F : ℝ × ℝ → ℂ)
    (hF : ContDiffOn ℝ 2 F ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1))
    (t h : ℝ) (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun u : ℝ => deriv (fun x : ℝ => F (u, x)) h) t =
      deriv (fun x : ℝ => deriv (fun u : ℝ => F (u, x)) t) h := by
  have ho : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :=
    isOpen_univ.prod isOpen_Ioo
  have hat (u x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      ContDiffAt ℝ 2 F (u, x) :=
    hF.contDiffAt (ho.mem_nhds ⟨Set.mem_univ u, hx⟩)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (t, h) :=
    ((hat t h hh).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hct : HasDerivAt (fun u : ℝ => (u, h)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t h)
  have hch : HasDerivAt (fun x : ℝ => (t, x)) (0, 1) h :=
    (hasDerivAt_const h t).prodMk (hasDerivAt_id h)
  have hdt : HasDerivAt (fun u : ℝ => fderiv ℝ F (u, h))
      (fderiv ℝ (fderiv ℝ F) (t, h) (1, 0)) t :=
    hd.hasFDerivAt.comp_hasDerivAt t hct
  have hdh : HasDerivAt (fun x : ℝ => fderiv ℝ F (t, x))
      (fderiv ℝ (fderiv ℝ F) (t, h) (0, 1)) h :=
    hd.hasFDerivAt.comp_hasDerivAt h hch
  have het : deriv (fun u : ℝ => fderiv ℝ F (u, h) (0, 1)) t =
      fderiv ℝ (fderiv ℝ F) (t, h) (1, 0) (0, 1) := by
    simpa only [ContinuousLinearMap.map_zero, add_zero] using
      (hdt.clm_apply (hasDerivAt_const t ((0, 1) : ℝ × ℝ))).deriv
  have heh : deriv (fun x : ℝ => fderiv ℝ F (t, x) (1, 0)) h =
      fderiv ℝ (fderiv ℝ F) (t, h) (0, 1) (1, 0) := by
    simpa only [ContinuousLinearMap.map_zero, add_zero] using
      (hdh.clm_apply (hasDerivAt_const h ((1, 0) : ℝ × ℝ))).deriv
  have eqt : (fun u : ℝ => deriv (fun x : ℝ => F (u, x)) h) =ᶠ[𝓝 t]
      (fun u : ℝ => fderiv ℝ F (u, h) (0, 1)) := by
    exact Filter.Eventually.of_forall fun u =>
      height_slice_deriv F u h ((hat u h hh).differentiableAt (by norm_num))
  have eqh : (fun x : ℝ => deriv (fun u : ℝ => F (u, x)) t) =ᶠ[𝓝 h]
      (fun x : ℝ => fderiv ℝ F (t, x) (1, 0)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hh] with x hx
    exact radial_slice_deriv F t x ((hat t x hx).differentiableAt (by norm_num))
  rw [eqt.deriv_eq, eqh.deriv_eq, het, heh]
  exact ((hat t h hh).isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)

theorem original_height_radial_mixed_commute
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t h : ℝ)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) (k : Fin 24) :
    deriv (fun u : ℝ =>
      KWCPhys363.heightDeriv (KWCPhys363.prof v n u) h k) t =
    deriv (fun x : ℝ => KWCPhys363.radialDeriv v n t x k) h := by
  have hfinite : ContDiffOn ℝ 2
      (fun th : ℝ × ℝ => KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :=
    (contDiffOn_infty.mp
      (CPhysOriginalFourierJointInterior093.original_profile_joint_interior_contDiffOn
        v hv n)) 2
  have hk : ContDiffOn ℝ 2
      (fun th : ℝ × ℝ => KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2 k)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :=
    contDiffOn_pi.mp hfinite k
  exact mixed_from_chart _ hk t h hh

end CPhysOriginalFourierMixedDerivatives099
