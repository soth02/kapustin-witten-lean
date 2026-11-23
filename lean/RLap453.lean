import Boundary437
set_option autoImplicit false
noncomputable section
namespace KWRLap453
open KWCoordinateLaplacian
open scoped Topology ContDiff

/-- Definitional bridge (L-477e8996511a): the classical Laplacian, the sum over the
three unit vectors of the second Frechet derivative. No accepted written step is replaced. -/
def classicalLap (u : Point → ℝ) (p : Point) : ℝ :=
  fderiv ℝ (fderiv ℝ u) p ((1:ℝ),(0:ℝ),(0:ℝ)) ((1:ℝ),(0:ℝ),(0:ℝ)) +
  fderiv ℝ (fderiv ℝ u) p ((0:ℝ),(1:ℝ),(0:ℝ)) ((0:ℝ),(1:ℝ),(0:ℝ)) +
  fderiv ℝ (fderiv ℝ u) p ((0:ℝ),(0:ℝ),(1:ℝ)) ((0:ℝ),(0:ℝ),(1:ℝ))

/-- One slice: a C^2 function on an open set, restricted to a line through a point of the set. -/
theorem slice_second {U : Set Point} (hU : IsOpen U) {u : Point → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (γ : ℝ → Point) (v : Point)
    (hγ : ∀ t, HasDerivAt γ v t) (a : ℝ) (ha : γ a ∈ U) :
    SliceRegular1 (fun t => u (γ t)) a ∧
      HasDerivAt (deriv (fun t => u (γ t))) (fderiv ℝ (fderiv ℝ u) (γ a) v v) a := by
  have hcont : Continuous γ := continuous_iff_continuousAt.2 (fun t => (hγ t).continuousAt)
  have hnear : ∀ᶠ t in 𝓝 a, γ t ∈ U := hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds ha)
  have hdiff : ∀ q ∈ U, DifferentiableAt ℝ u q := fun q hq =>
    (hu.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)
  have hloc : ∀ᶠ t in 𝓝 a, HasDerivAt (fun s => u (γ s)) (fderiv ℝ u (γ t) v) t := by
    filter_upwards [hnear] with t ht
    exact (hdiff _ ht).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hC1 : ContDiffAt ℝ 1 (fderiv ℝ u) (γ a) :=
    (hu.contDiffAt (hU.mem_nhds ha)).fderiv_right (m := 1) (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (γ a)) (γ a) :=
    (hC1.differentiableAt (by norm_num)).hasFDerivAt
  have hg : HasDerivAt (fun t => fderiv ℝ u (γ t) v) (fderiv ℝ (fderiv ℝ u) (γ a) v v) a := by
    have h1 := hD.comp_hasDerivAt a (hγ a)
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt a h1
  have he : deriv (fun s => u (γ s)) =ᶠ[𝓝 a] (fun t => fderiv ℝ u (γ t) v) :=
    hloc.mono (fun t ht => ht.deriv)
  exact ⟨sliceRegular1_of_jets _ _ a _ hloc hg, hg.congr_of_eventuallyEq he⟩

theorem hasDerivAt_xLine (p : Point) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((s, p.2.1, p.2.2) : Point)) ((1:ℝ),(0:ℝ),(0:ℝ)) t :=
  (hasDerivAt_id t).prodMk ((hasDerivAt_const t p.2.1).prodMk (hasDerivAt_const t p.2.2))

theorem hasDerivAt_wLine (p : Point) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((p.1, s, p.2.2) : Point)) ((0:ℝ),(1:ℝ),(0:ℝ)) t :=
  (hasDerivAt_const t p.1).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t p.2.2))

theorem hasDerivAt_yLine (p : Point) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((p.1, p.2.1, s) : Point)) ((0:ℝ),(0:ℝ),(1:ℝ)) t :=
  (hasDerivAt_const t p.1).prodMk ((hasDerivAt_const t p.2.1).prodMk (hasDerivAt_id t))

/-- R-LAP: on an open set, for a C^2 function, the slice Laplacian is the classical one,
and the slices are regular in the accepted sense. -/
theorem rlap {U : Set Point} (hU : IsOpen U) {u : Point → ℝ}
    (hu : ContDiffOn ℝ 2 u U) {p : Point} (hp : p ∈ U) :
    laplacian u p = classicalLap u p ∧ SliceRegular u p := by
  have hx := slice_second hU hu _ _ (hasDerivAt_xLine p) p.1 hp
  have hw := slice_second hU hu _ _ (hasDerivAt_wLine p) p.2.1 hp
  have hy := slice_second hU hu _ _ (hasDerivAt_yLine p) p.2.2 hp
  refine ⟨?_, hx.1, hw.1, hy.1⟩
  unfold laplacian classicalLap
  rw [show xSlice u p = fun t => u (t, p.2.1, p.2.2) from rfl,
    show wSlice u p = fun t => u (p.1, t, p.2.2) from rfl,
    show ySlice u p = fun t => u (p.1, p.2.1, t) from rfl,
    hx.2.deriv, hw.2.deriv, hy.2.deriv]

end KWRLap453
