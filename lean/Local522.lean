import Approx517
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
set_option autoImplicit false
noncomputable section
namespace KWSmooth522
open KWCoordinateLaplacian MeasureTheory ContinuousLinearMap Metric Set Filter
open scoped Convolution ContDiff Topology Manifold

noncomputable def CompactLocalization : Prop :=
  ∀ (U K : Set Point) (v : Point → ℝ), IsOpen U → IsCompact K → K ⊆ U →
    ContDiffOn ℝ 2 v U → ∃ g : Point → ℝ, HasCompactSupport g ∧ ContDiff ℝ 2 g ∧
      ∃ V : Set Point, IsOpen V ∧ K ⊆ V ∧ EqOn g v V

theorem compact_localization : CompactLocalization := by
  intro U K v hU hK hKU hv
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨chi, hchi1, hchi0, hchir⟩ :=
    exists_smooth_one_nhds_of_subset_interior (𝓘(ℝ, Point)) hK.isClosed hKL
  have hcd : ContDiff ℝ ∞ (chi : Point → ℝ) := chi.contMDiff.contDiff
  have hs : tsupport (chi : Point → ℝ) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro x hx
    by_contra h
    exact hx (hchi0 x h)
  have hcc : HasCompactSupport (chi : Point → ℝ) := hL.of_isClosed_subset isClosed_closure hs
  refine ⟨fun x => chi x * v x, hcc.mul_right, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (hcd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.mul (hv.contDiffAt (hU.mem_nhds hx))
    · have hxL : x ∉ L := fun h => hx (hLU h)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hxL] with y hy
      simp [hchi0 y hy]
  · obtain ⟨V, hV, hKV, heq⟩ := mem_nhdsSet_iff_exists.mp hchi1
    refine ⟨V, hV, hKV, ?_⟩
    intro x hx
    have hh : chi x = 1 := heq hx
    change chi x * v x = v x
    rw [hh, one_mul]

theorem jets_eq_of_germ (f g : Point → ℝ) (x : Point) (h : f =ᶠ[𝓝 x] g) (j : ℕ) :
    iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x := by
  have hh : f =ᶠ[𝓝[Set.univ] x] g := by simpa using h
  simpa only [iteratedFDerivWithin_univ] using hh.iteratedFDerivWithin_eq h.self_of_nhds j
end KWSmooth522


