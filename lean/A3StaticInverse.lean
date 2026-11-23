import A3InverseInterface
import A3GraphInverse

/-! Conditional inverse of the actual closed static graph from the named
core assumptions INV. This proves the functional-analytic implication,
not INV, any spectral classification, or a KW existence theorem. -/
noncomputable section
namespace KWA3StaticInverse
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA2CoreSobolev KWA3EnergyCarrier KWA3OutputL2 KWA3StaticCore KWA3StaticGraph
open KWA3InverseInterface KWA3GraphInverse MeasureTheory Set Filter
open scoped Topology

theorem static_graph_inverse (d:Data) (hs:ScalarSmooth d) (nu C:ℝ)
    (hI:INV d hs nu C) :
    ∃R:OutputL2→L[ℝ]EnergyCarrier nu, ‖R‖≤C ∧
      (∀f:OutputL2,(R f,f)∈closedGraph d hs nu) ∧
      (∀X:EnergyCarrier nu,∀f:OutputL2,(X,f)∈closedGraph d hs nu → X=R f) ∧
      Function.Injective R := by
  have hd:DenseRange (fun z:closedGraph d hs nu=>z.val.2) := by
    apply (core_output_dense d hs nu C hI).mono
    intro f hf
    obtain ⟨z,hz,he⟩:=hf
    exact ⟨⟨z,(coreGraph d hs nu).le_topologicalClosure hz⟩,he⟩
  obtain ⟨R,hR,hmem,hunique⟩:=inverse_exists (closedGraph d hs nu)
    (closed_graph d hs nu) C hI.1.le
    (fun z hz=>graph_coercivity d hs nu C hI z.1 z.2 hz) hd
  exact ⟨R,hR,hmem,hunique,inverse_injective (closedGraph d hs nu)
    (graph_single_valued d hs nu) R hmem⟩

/-- Inverse values lie in the closure of the same actual core graph:
there is one sequence with both energy and static-output L2 convergence. -/
theorem inverse_core_sequence (d:Data) (hs:ScalarSmooth d) (nu:ℝ)
    (R:OutputL2→L[ℝ]EnergyCarrier nu)
    (hR:∀f:OutputL2,(R f,f)∈closedGraph d hs nu) (f:OutputL2) :
    ∃u:ℕ→Correction,∃hu:∀n,Core (u n),
      Tendsto (fun n=>(coreElement nu (u n) (hu n),staticCoreOutput d hs nu (u n) (hu n)))
        atTop (𝓝 (R f,f)) := graph_sequence d hs nu (R f) f (hR f)

end KWA3StaticInverse
