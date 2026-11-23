import Input2PhysicalDefectModes
open Input2PolarTensorCore946 Input2PolarNullTransport925 KWSzaHtail258 Set MeasureTheory Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

theorem test_weighted_memLp (f : Euc3→CValue) (hf : ContDiff ℝ ∞ f)
    (hK : tsupport (fun n : Sphere3=>f (n:Euc3))⊆{n : Sphere3|0<(n:Euc3) 2}) :
    MemLp (fun n : Sphere3=>((n:Euc3) 2)⁻¹ • f (n:Euc3)) 2 sigma := by
  let g := fun n : Sphere3=>((n:Euc3) 2)⁻¹ • f (n:Euc3)
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro n
    by_cases hn : n∈tsupport (fun n : Sphere3=>f (n:Euc3))
    · exact (((EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).continuous.comp continuous_subtype_val).continuousAt.inv₀
        (ne_of_gt (hK hn))).smul (hf.continuous.comp continuous_subtype_val).continuousAt
    · have h : g=ᶠ[𝓝 n] 0 := by
        filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hn] with m hm
        change f (m:Euc3)=0 at hm
        simp only [g,hm,smul_zero,Pi.zero_apply]
      exact (continuousAt_congr h).mpr continuousAt_const
  letI : CompactSpace Sphere3 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:Euc3) 1)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C (.of_forall fun n=>hC n (mem_univ n))

end Input2KnotRecovery
