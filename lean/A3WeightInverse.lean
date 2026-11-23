import A3WeightGraph
import A3StaticInverse
import A3GraphPerturbation

/-! Transfer the literal INV clauses from weight zero. Base INV remains
an explicit analytic hypothesis; the weighted range clause is derived. -/
noncomputable section
set_option maxHeartbeats 500000
namespace KWA3WeightInverse
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA2CoreSobolev KWA3EnergyCarrier KWA3OutputL2 KWA3StaticCore KWA3StaticGraph
open KWA3CoreWeightCoercivity KWA3WeightNormalization KWA3WeightGraph
open KWA3InverseInterface KWA3StaticInverse KWA3GraphPerturbation
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

/-- Range on the actual weighted closed graph, obtained by bounded
perturbation on the identified normalized unweighted carrier. -/
theorem weighted_graph_onto (d:Data) (hs:ScalarSmooth d) (nu C:ℝ)
    (hI:INV d hs 0 C) (hsmall:C*|nu|≤1/2) :
    ∀f:OutputL2,∃X:EnergyCarrier nu,(X,f)∈closedGraph d hs nu := by
  obtain ⟨R0,hR0,hmem,hunique,_⟩:=static_graph_inverse d hs 0 C hI
  have hp:‖weightPerturbation nu‖*C≤1/2 :=
    (mul_le_mul_of_nonneg_right (weight_perturbation_bound nu) hI.1.le).trans
      (by simpa only [mul_comm] using hsmall)
  obtain ⟨R,_hR,hr,_hu⟩:=perturbed_inverse_exists (closedGraph d hs 0)
    R0 C hI.1.le hR0 hmem hunique (weightPerturbation nu) hp
  intro f
  refine ⟨(KWA3WeightNormalization.normalize nu).symm (R f),?_⟩
  have hh:=graph_from_zero d hs nu (R f) (f-weightPerturbation nu (R f)) (hr f)
  simpa only [fromZero,sub_add_cancel] using hh

private theorem annihilator_from_graph_onto (d:Data) (hs:ScalarSmooth d) (nu:ℝ)
    (honto:∀f:OutputL2,∃X:EnergyCarrier nu,(X,f)∈closedGraph d hs nu)
    (f:OutputL2)
    (hf:∀u:Correction,∀hu:Core u,⟪f,staticCoreOutput d hs nu u hu⟫_ℝ=0) : f=0 := by
  obtain ⟨X,hX⟩:=honto f
  obtain ⟨u,hu,hlim⟩:=graph_sequence d hs nu X f hX
  have ho:Tendsto (fun n=>staticCoreOutput d hs nu (u n) (hu n)) atTop (𝓝 f):=
    continuous_snd.continuousAt.tendsto.comp hlim
  have hi:Tendsto (fun n=>⟪f,staticCoreOutput d hs nu (u n) (hu n)⟫_ℝ)
      atTop (𝓝 ⟪f,f⟫_ℝ) := tendsto_const_nhds.inner ho
  have hz:Tendsto (fun n=>⟪f,staticCoreOutput d hs nu (u n) (hu n)⟫_ℝ)
      atTop (𝓝 (0:ℝ)) := by
    simpa only [hf] using (tendsto_const_nhds : Tendsto (fun _n:ℕ=>(0:ℝ)) atTop (𝓝 0))
  exact (inner_self_eq_zero).mp (tendsto_nhds_unique hi hz)

/-- The two literal INV clauses are both transferred, with doubled
constant; neither the base lower bound nor its range is proved here. -/
theorem INV_from_zero (d:Data) (hs:ScalarSmooth d) (nu C:ℝ)
    (hI:INV d hs 0 C) (hsmall:C*|nu|≤1/2) : INV d hs nu (2*C) := by
  refine ⟨by linarith [hI.1],?_,?_⟩
  · intro u hu
    have hs1:C*|nu|<1:=by linarith
    have hc:=weighted_core_coercivity d hs nu C hI.1.le hs1 hI.2.1 u hu
    have hd:0<1-C*|nu|:=by linarith
    have hratio:C/(1-C*|nu|)≤2*C := by
      apply (div_le_iff₀ hd).mpr
      nlinarith [hI.1]
    exact hc.trans (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
  · exact annihilator_from_graph_onto d hs nu (weighted_graph_onto d hs nu C hI hsmall)

end KWA3WeightInverse
