import Support314
/-! Job 329 (repair 2 of ORDINARY-EXTXLAMS-SUPPORT-Lean), first test: the face lemma. If `F` is
differentiable on `halfSpace` and vanishes on `halfSpace \ Q0box k`, then at every point of
`halfSpace \ Q0box k` both `F` and its Frechet derivative vanish. The derivative vanishes because
the zero set contains a closed half-space through the point (a convex set with nonempty interior),
on which the within-derivative is unique. -/
noncomputable section
open Set Filter
open scoped Topology Classical

namespace KWExtXlamS329
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWExtXlamS314

/-- Generic: `F` vanishes on `halfSpace` inside a closed half-space `{r <= l w}` containing `z`,
so `fderiv F z = 0`. -/
theorem fderiv_zero_of_halfspace (F : StateField) (hF : DifferentiableOn ℝ F halfSpace)
    (l : Point →ₗ[ℝ] ℝ) (r : ℝ) (hne : ∃ w, r < l w) {z : Point} (hzH : z ∈ halfSpace) (hz : r ≤ l z)
    (h0 : ∀ w ∈ halfSpace, r ≤ l w → F w = 0) : fderiv ℝ F z = 0 := by
  set S : Set Point := {w | r ≤ l w} with hS
  have hconv : Convex ℝ S := convex_halfSpace_ge l.isLinear r
  have hlc : Continuous l := l.continuous_of_finiteDimensional
  have hint : (interior S).Nonempty := by
    obtain ⟨w, hw⟩ := hne
    refine ⟨w, ?_⟩
    have hop : IsOpen {w : Point | r < l w} := isOpen_lt continuous_const hlc
    exact interior_mono (fun x (hx : r < l x) => le_of_lt hx) (hop.interior_eq ▸ hw)
  have huniq : UniqueDiffWithinAt ℝ S z := uniqueDiffWithinAt_convex hconv hint (subset_closure hz)
  have h1 : HasFDerivWithinAt F (fderiv ℝ F z) S z :=
    (hF.differentiableAt (halfSpace_open.mem_nhds hzH)).hasFDerivAt.hasFDerivWithinAt
  have h2 : HasFDerivWithinAt F (0 : Point →L[ℝ] KWA1BackgroundInteraction.State) S z := by
    refine (hasFDerivWithinAt_const (0 : KWA1BackgroundInteraction.State) z S).congr_of_eventuallyEq ?_ (h0 z hzH hz)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (halfSpace_open.mem_nhds hzH), self_mem_nhdsWithin] with w hwH hwS
    exact h0 w hwH hwS
  exact huniq.eq h1 h2

/-- A point of `halfSpace` outside `Q0box k` lies in one of the closed half-spaces
`{a k <= w j}`, `{w j <= -a k}` (j tangential) or `{4 <= w 3}`. -/
theorem notQ0box_cases (k : ℕ) {z : Point} (hzH : z ∈ halfSpace) (hz : z ∉ Q0box k) :
    (∃ j : Fin 3, a k ≤ z (Fin.castSucc j)) ∨ (∃ j : Fin 3, z (Fin.castSucc j) ≤ -a k) ∨ 4 ≤ z 3 := by
  by_contra hcon
  push_neg at hcon
  exact hz ⟨fun j => ⟨hcon.2.1 j, hcon.1 j⟩, hzH, hcon.2.2⟩

/-- FACE LEMMA (first test). `F` differentiable on `halfSpace`, zero on `halfSpace \ Q0box k`:
at every point of `halfSpace \ Q0box k`, `F z = 0` and `fderiv F z = 0`. -/
theorem face_lemma (k : ℕ) (F : StateField) (hF : DifferentiableOn ℝ F halfSpace)
    (h0 : ∀ z ∈ halfSpace, z ∉ Q0box k → F z = 0) {z : Point} (hzH : z ∈ halfSpace) (hz : z ∉ Q0box k) :
    F z = 0 ∧ fderiv ℝ F z = 0 := by
  refine ⟨h0 z hzH hz, ?_⟩
  rcases notQ0box_cases k hzH hz with ⟨j, hj⟩ | ⟨j, hj⟩ | h3
  · refine fderiv_zero_of_halfspace F hF (LinearMap.proj (Fin.castSucc j)) (a k)
      ⟨fun _ => a k + 1, by simp⟩ hzH hj (fun w hwH hw => h0 w hwH ?_)
    intro hwQ; have := (hwQ.1 j).2; simp only [LinearMap.proj_apply] at hw; linarith
  · refine fderiv_zero_of_halfspace F hF (-LinearMap.proj (Fin.castSucc j)) (a k)
      ⟨fun _ => -(a k + 1), by simp⟩ hzH (by simp only [LinearMap.neg_apply, LinearMap.proj_apply]; linarith)
      (fun w hwH hw => h0 w hwH ?_)
    intro hwQ; have := (hwQ.1 j).1; simp only [LinearMap.neg_apply, LinearMap.proj_apply] at hw; linarith
  · refine fderiv_zero_of_halfspace F hF (LinearMap.proj 3) 4
      ⟨fun _ => 5, by simp; norm_num⟩ hzH h3 (fun w hwH hw => h0 w hwH ?_)
    intro hwQ; have := hwQ.2.2; simp only [LinearMap.proj_apply] at hw; linarith

end KWExtXlamS329
