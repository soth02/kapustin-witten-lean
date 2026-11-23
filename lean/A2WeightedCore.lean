import A2CoreSobolev

/-! Weighting preserves the actual compact interior core, with the derivative
of the weight retained in the energy definition. -/
noncomputable section
namespace KWA2WeightedCore
open KWTargetPerturbation KWTargetEnergy KWA2CoreSobolev
open Set Filter
open scoped Topology ContDiff

theorem value_weighted (epsilon:ℝ) (v:Correction) :
    correctionValue (weightedCorrection epsilon v)=
      fun p=>(weight epsilon (p 3))⁻¹ • correctionValue v p := rfl

theorem core_weighted (epsilon:ℝ) (v:Correction) (hv:Core v) :
    Core (weightedCorrection epsilon v) := by
  have ht:tsupport (correctionValue (weightedCorrection epsilon v))⊆
      tsupport (correctionValue v) := by
    rw [value_weighted]
    exact tsupport_smul_subset_right _ _
  refine ⟨?_,?_,ht.trans hv.2.2⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp:p∈halfSpace
    · exact (weighted_smooth epsilon v hv.1.contDiffOn).contDiffAt
        ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hp)
    · have hn:p∉tsupport (correctionValue v):=fun h=>hp (hv.2.2 h)
      have he:correctionValue v=ᶠ[𝓝 p] 0:=not_mem_tsupport_iff_eventuallyEq.mp hn
      apply (contDiffAt_const (c:=(0:KWStaticKWAlgebra.Fields×KWStaticKWAlgebra.Fields))).congr_of_eventuallyEq
      filter_upwards [he] with q hq
      simp [value_weighted,hq]
  · exact hv.2.1.of_isClosed_subset (isClosed_tsupport _) ht

theorem core_sub (u v:Correction) (hu:Core u) (hv:Core v) : Core (u-v) := by
  have he:correctionValue (u-v)=correctionValue u-correctionValue v:=rfl
  have ht:tsupport (correctionValue (u-v))⊆
      tsupport (correctionValue u)∪tsupport (correctionValue v) := by
    rw [he]
    apply closure_minimal
    · intro p hp
      by_contra hn
      have hu0:correctionValue u p=0:=image_eq_zero_of_nmem_tsupport
        (fun h=>hn (Or.inl h))
      have hv0:correctionValue v p=0:=image_eq_zero_of_nmem_tsupport
        (fun h=>hn (Or.inr h))
      exact hp (by simp [hu0,hv0])
    · exact (isClosed_tsupport _).union (isClosed_tsupport _)
  refine ⟨?_,?_,?_⟩
  · rw [he]; exact hu.1.sub hv.1
  · exact (hu.2.1.union hv.2.1).of_isClosed_subset (isClosed_tsupport _) ht
  · exact ht.trans (union_subset hu.2.2 hv.2.2)

end KWA2WeightedCore
