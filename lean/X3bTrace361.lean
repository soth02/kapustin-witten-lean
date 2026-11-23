import XprimeU1
import Seam272

noncomputable section
set_option autoImplicit false
namespace KWXprimeX3b361
open Set Filter
open scoped Topology
open KWTargetPerturbation

/-- The literal projector, bundled continuously by finite dimensionality. -/
noncomputable def projected : KWFmu370.St →L[ℝ] KWFmu370.St :=
  LinearMap.toContinuousLinearMap KWXprimeU0.PiPlus

theorem projected_apply (v : KWFmu370.St) : projected v = KWXprimeU0.PiPlus v := rfl

/-- Uniform convergence on the full open slab preserves the interior upper trace.
The C1 hypothesis is retained in the frozen consumer interface, but is not used. -/
theorem traceBC_of_uniform (u : ℕ → Point → KWFmu370.St) (U : Point → KWFmu370.St)
    (htr : ∀ n, KWXprimeU1.TraceBC (u n))
    (hU : ContDiffOn ℝ 1 U KWMW272.Slab)
    (hunif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p ∈ KWMW272.Slab, ‖u n p - U p‖ < ε) :
    KWXprimeU1.TraceBC U := by
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C : ℝ := ‖projected‖ + 1
  have hC : 0 < C := by dsimp [C]; linarith [norm_nonneg projected]
  have hPC : ‖projected‖ ≤ C := by dsimp [C]; linarith
  have hδ : 0 < ε / (2 * C) := div_pos hε (mul_pos (by norm_num) hC)
  obtain ⟨N, hN⟩ := hunif (ε / (2 * C)) hδ
  have htrace := (Metric.tendsto_nhds.mp (htr N x)) (ε / 2) (by linarith)
  filter_upwards [htrace, self_mem_nhdsWithin] with y hy hys
  have hp := KWXprimeU1.atHeight_slab x hys
  have herr : ‖U (KWXprimeU1.atHeight x y) - u N (KWXprimeU1.atHeight x y)‖ <
      ε / (2 * C) := by
    rw [norm_sub_rev]
    exact hN N le_rfl _ hp
  have hsmall : ‖projected (U (KWXprimeU1.atHeight x y) -
      u N (KWXprimeU1.atHeight x y))‖ < ε / 2 := by
    calc
      _ ≤ ‖projected‖ * ‖U (KWXprimeU1.atHeight x y) - u N (KWXprimeU1.atHeight x y)‖ :=
        projected.le_opNorm _
      _ ≤ C * ‖U (KWXprimeU1.atHeight x y) - u N (KWXprimeU1.atHeight x y)‖ :=
        mul_le_mul_of_nonneg_right hPC (norm_nonneg _)
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left herr hC
      _ = ε / 2 := by field_simp; ring
  have hy' : ‖projected (u N (KWXprimeU1.atHeight x y))‖ < ε / 2 := by
    simpa only [dist_zero_right, projected_apply] using hy
  rw [dist_zero_right]
  change ‖projected (U (KWXprimeU1.atHeight x y))‖ < ε
  calc
    _ = ‖projected (U (KWXprimeU1.atHeight x y) - u N (KWXprimeU1.atHeight x y)) +
        projected (u N (KWXprimeU1.atHeight x y))‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ ‖projected (U (KWXprimeU1.atHeight x y) - u N (KWXprimeU1.atHeight x y))‖ +
        ‖projected (u N (KWXprimeU1.atHeight x y))‖ := norm_add_le _ _
    _ < ε := by linarith

end KWXprimeX3b361
