import CoordinateLaplacian
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Compact-domain comparison. Compactness and boundary assumptions are explicit;
no solution existence or unbounded-domain maximum principle is assumed. -/
noncomputable section
open Set
open scoped Topology
namespace KWCompactScalarComparison

/-- A positive value forces a positive interior local maximum when the boundary
values are nonpositive. The empty compact set therefore requires no special case. -/
theorem positive_interior_max {E : Type*} [TopologicalSpace E] (K : Set E)
    (hK : IsCompact K) (v : E → ℝ) (hv : ContinuousOn v K)
    (hb : ∀ p ∈ K \ interior K, v p ≤ 0) (p : E) (hp : p ∈ K) (hpos : 0 < v p) :
    ∃ a ∈ interior K, 0 < v a ∧ IsLocalMax v a := by
  obtain ⟨a, ha, hmax⟩ := hK.exists_isMaxOn ⟨p,hp⟩ hv
  have hapos : 0 < v a := lt_of_lt_of_le hpos ((isMaxOn_iff.mp hmax) p hp)
  have hai : a ∈ interior K := by
    by_contra hn
    have hnonpos := hb a ⟨ha,hn⟩
    linarith
  exact ⟨a,hai,hapos,hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hai)⟩

/-- The semilinear zero-order term has the comparison direction used by the
upper polarized barrier. Q may vanish. -/
theorem strict_laplacian_gap (Lu LW Q u W : ℝ) (hQ : 0 ≤ Q) (huw : W < u)
    (hu : 0 ≤ Lu + Q*Real.exp (-2*u))
    (hW : LW + Q*Real.exp (-2*W) < 0) : 0 < Lu-LW := by
  have he : Real.exp (-2*u) ≤ Real.exp (-2*W) := Real.exp_le_exp.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_left he hQ
  linarith

open KWCoordinateLaplacian

/-- Strict upper comparison on any compact set. Boundary values mean K minus
its interior; slice regularity and differential inequalities are only interior
hypotheses. No regular boundary, positive Q, or existence assumption is needed. -/
theorem strict_comparison (K : Set Point) (hK : IsCompact K) (u W Q : Point → ℝ)
    (hu : ContinuousOn u K) (hW : ContinuousOn W K)
    (hureg : ∀ p ∈ interior K, SliceRegular u p)
    (hWreg : ∀ p ∈ interior K, SliceRegular W p)
    (hboundary : ∀ p ∈ K \ interior K, u p ≤ W p)
    (hQ : ∀ p ∈ interior K, 0 ≤ Q p)
    (hsub : ∀ p ∈ interior K, 0 ≤ scalarResidual Q u p)
    (hsuper : ∀ p ∈ interior K, scalarResidual Q W p < 0) :
    ∀ p ∈ K, u p ≤ W p := by
  intro p hp
  by_contra hn
  have hpos : 0 < u p-W p := sub_pos.mpr (lt_of_not_ge hn)
  obtain ⟨a, hai, hapos, hmax⟩ := positive_interior_max K hK (fun z => u z-W z)
    (hu.sub hW) (fun z hz => sub_nonpos.mpr (hboundary z hz)) p hp hpos
  have hr := sliceRegular_sub (f := u) (g := W) (p := a) (hureg a hai) (hWreg a hai)
  have hl := laplacian_nonpos (fun z => u z-W z) a hmax hr
  rw [laplacian_sub (f := u) (g := W) (p := a) (hureg a hai) (hWreg a hai)] at hl
  have hg := strict_laplacian_gap (laplacian u a) (laplacian W a) (Q a) (u a) (W a)
    (hQ a hai) (sub_pos.mp hapos) (hsub a hai) (hsuper a hai)
  linarith

#print axioms positive_interior_max
#print axioms strict_laplacian_gap
#print axioms strict_comparison
end KWCompactScalarComparison
