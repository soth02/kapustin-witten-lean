import Leaves659
set_option autoImplicit false
noncomputable section
open Filter Topology KWCoordinateLaplacian
namespace KWHBar675
private theorem regular1_congr {f g : ℝ → ℝ} {a : ℝ}
    (h : f =ᶠ[𝓝 a] g) : SliceRegular1 f a ↔ SliceRegular1 g a := by
  constructor <;> intro hr
  · refine ⟨?_, h.deriv.differentiableAt_iff.mp hr.2⟩
    filter_upwards [h.eventuallyEq_nhds, hr.1] with t ht hd
    exact ht.differentiableAt_iff.mp hd
  · refine ⟨?_, h.deriv.differentiableAt_iff.mpr hr.2⟩
    filter_upwards [h.eventuallyEq_nhds, hr.1] with t ht hd
    exact ht.differentiableAt_iff.mpr hd
/-- The actual coordinate jets depend only on the germ. No smoothness is assumed
for the Laplacian equality: Lean's totalized derivative is itself local. -/
theorem germ_locality {f g : Point → ℝ} {p : Point} (h : f =ᶠ[𝓝 p] g) :
    (SliceRegular f p ↔ SliceRegular g p) ∧ laplacian f p = laplacian g p := by
  have hx : xSlice f p =ᶠ[𝓝 p.1] xSlice g p :=
    h.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hw : wSlice f p =ᶠ[𝓝 p.2.1] wSlice g p :=
    h.comp_tendsto (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
  have hy : ySlice f p =ᶠ[𝓝 p.2.2] ySlice g p :=
    h.comp_tendsto (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
  exact ⟨and_congr (regular1_congr hx) (and_congr (regular1_congr hw) (regular1_congr hy)),
    by simp only [laplacian, hx.deriv.deriv_eq, hw.deriv.deriv_eq, hy.deriv.deriv_eq]⟩
theorem germ_witness (p : Point) :
    (SliceRegular (fun _ : Point => (-1 : ℝ)) p ↔
      SliceRegular (fun _ : Point => (-1 : ℝ)) p) ∧
    laplacian (fun _ : Point => (-1 : ℝ)) p = laplacian (fun _ : Point => (-1 : ℝ)) p :=
  germ_locality (Filter.EventuallyEq.refl _ _)
end KWHBar675
