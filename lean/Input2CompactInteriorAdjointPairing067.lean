import Input2InteriorGraphApproximation067
import Density644R277
import Mathlib.Analysis.InnerProductSpace.Continuous
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology ContDiff Pointwise ComplexInnerProductSpace InnerProductSpace
namespace Input2CompactInteriorAdjointPairing067
open KWSeamm280 KWSzaHtail258

theorem compact_interior_adjoint_pairing
    (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain)
    (K : Set X3) (hK : IsCompact K)
    (hKpos : K ⊆ {x : X3 | 0 < x 2})
    (hu : ∀ᵐ x ∂muX, x ∉ K →
      ((u : Carrier muX) : X3 → CValue) x = 0)
    (v : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain) :
    ⟪LinearPMap.adjoint (KWHx644.T_d d hs) u, (v : Carrier muX)⟫_ℂ =
      ⟪(u : Carrier muX), LinearPMap.adjoint (KWHx644.T_d d hs) v⟫_ℂ := by
  obtain ⟨t, hin, hout⟩ :=
    (Input2InteriorGraphApproximation067.compact_interior_graph_approximation
      d hs u K hK hKpos hu).1
  have hformal :=
    (LinearPMap.adjoint_isFormalAdjoint (KWHx644.T_d_dense d hs)).symm
  have hleft : Tendsto
      (fun n => ⟪KWHx644.T_d d hs (t n), (v : Carrier muX)⟫_ℂ) atTop
      (𝓝 ⟪LinearPMap.adjoint (KWHx644.T_d d hs) u, (v : Carrier muX)⟫_ℂ) :=
    hout.inner tendsto_const_nhds
  have hright : Tendsto
      (fun n => ⟪(t n : Carrier muX), LinearPMap.adjoint (KWHx644.T_d d hs) v⟫_ℂ)
      atTop
      (𝓝 ⟪(u : Carrier muX), LinearPMap.adjoint (KWHx644.T_d d hs) v⟫_ℂ) :=
    hin.inner tendsto_const_nhds
  have hseq :
      (fun n => ⟪KWHx644.T_d d hs (t n), (v : Carrier muX)⟫_ℂ) =
      (fun n => ⟪(t n : Carrier muX), LinearPMap.adjoint (KWHx644.T_d d hs) v⟫_ℂ) :=
    funext fun n => hformal (t n) v
  rw [← hseq] at hright
  exact tendsto_nhds_unique hleft hright

end Input2CompactInteriorAdjointPairing067
