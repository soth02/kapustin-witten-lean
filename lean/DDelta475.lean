import MinimumTarget

/-!
# DDelta475 (job energy-stepc3-ep45-typed-ep4f-r2-repair-lean-475)

Stage (a), row D-Delta of the accepted written 457 PROOF.md section 1: the coordinate `laplacian`
(sum of second derivatives of the three slices) equals the trace of the second Frechet derivative
at every point of the open half-space, under `ScalarSmooth d`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315.DDelta475

open KWCoordinateLaplacian
open scoped Topology ContDiff

/-- Second derivative along a line with constant velocity `v`, for `f` C^2 at the base point. -/
theorem second_along_line (f : Point → ℝ) (e : ℝ → Point) (v : Point) (t0 : ℝ)
    (he : ∀ t, HasDerivAt e v t) (hf : ContDiffAt ℝ 2 f (e t0)) :
    deriv (deriv (fun t => f (e t))) t0 = fderiv ℝ (fderiv ℝ f) (e t0) v v := by
  have hev : ∀ᶠ y in 𝓝 (e t0), ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hev' : ∀ᶠ t in 𝓝 t0, ContDiffAt ℝ 2 f (e t) :=
    ((he t0).continuousAt.tendsto).eventually hev
  have heq : deriv (fun t => f (e t)) =ᶠ[𝓝 t0] fun t => fderiv ℝ f (e t) v := by
    filter_upwards [hev'] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (he t)).deriv
  have hd1 : ContDiffAt ℝ 1 (fderiv ℝ f) (e t0) := hf.fderiv_right (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (e t0)) (e t0) :=
    (hd1.differentiableAt (by norm_num)).hasFDerivAt
  have hc : HasDerivAt (fun t => fderiv ℝ f (e t)) (fderiv ℝ (fderiv ℝ f) (e t0) v) t0 :=
    hD.comp_hasDerivAt t0 (he t0)
  have hcv : HasDerivAt (fun t => fderiv ℝ f (e t) v) (fderiv ℝ (fderiv ℝ f) (e t0) v v) t0 := by
    have := hc.clm_apply (hasDerivAt_const t0 v)
    simpa using this
  rw [heq.deriv_eq]
  exact hcv.deriv

theorem line_x (p : Point) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((s, p.2.1, p.2.2) : Point)) ((1, 0, 0) : Point) t :=
  (hasDerivAt_id t).prodMk ((hasDerivAt_const t p.2.1).prodMk (hasDerivAt_const t p.2.2))

theorem line_w (p : Point) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((p.1, s, p.2.2) : Point)) ((0, 1, 0) : Point) t :=
  (hasDerivAt_const t p.1).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t p.2.2))

theorem line_y (p : Point) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((p.1, p.2.1, s) : Point)) ((0, 0, 1) : Point) t :=
  (hasDerivAt_const t p.1).prodMk ((hasDerivAt_const t p.2.1).prodMk (hasDerivAt_id t))

/-- Trace of the second Frechet derivative in the coordinate directions of `ℝ × ℝ × ℝ`. -/
noncomputable def hessTrace (f : Point → ℝ) (p : Point) : ℝ :=
  fderiv ℝ (fderiv ℝ f) p ((1, 0, 0) : Point) ((1, 0, 0) : Point) +
    fderiv ℝ (fderiv ℝ f) p ((0, 1, 0) : Point) ((0, 1, 0) : Point) +
    fderiv ℝ (fderiv ℝ f) p ((0, 0, 1) : Point) ((0, 0, 1) : Point)

/-- D-Delta, generic: `laplacian f p = hessTrace f p` for `f` C^2 at `p`. -/
theorem laplacian_eq_hessTrace (f : Point → ℝ) (p : Point) (hf : ContDiffAt ℝ 2 f p) :
    laplacian f p = hessTrace f p := by
  unfold laplacian hessTrace xSlice wSlice ySlice
  rw [second_along_line f _ _ p.1 (line_x p) hf,
    second_along_line f _ _ p.2.1 (line_w p) hf,
    second_along_line f _ _ p.2.2 (line_y p) hf]

theorem isOpen_scalarHalfSpace : IsOpen KWMinimumTarget.scalarHalfSpace :=
  isOpen_lt continuous_const (continuous_snd.comp continuous_snd)

theorem contDiffAt_two_of_scalarSmooth (d : KWTargetApproximation.Data)
    (hS : KWMinimumTarget.ScalarSmooth d) (p : Point) (hp : p ∈ KWMinimumTarget.scalarHalfSpace) :
    ContDiffAt ℝ 2 d.scalar p := by
  have h := hS.contDiffAt (isOpen_scalarHalfSpace.mem_nhds hp)
  exact h.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))

/-- D-Delta (457 PROOF.md section 1, row T2) on the typed datum. -/
theorem DDelta (d : KWTargetApproximation.Data) (hS : KWMinimumTarget.ScalarSmooth d)
    (p : Point) (hp : p ∈ KWMinimumTarget.scalarHalfSpace) :
    laplacian d.scalar p = hessTrace d.scalar p :=
  laplacian_eq_hessTrace d.scalar p (contDiffAt_two_of_scalarSmooth d hS p hp)

end KWEnergyStepC3H2Model315.DDelta475
