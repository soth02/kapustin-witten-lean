import Input3PhysicalKernel

set_option autoImplicit false
namespace Input3GuardDensity

open KWTargetPerturbation Input3PhysicalKernel Set Filter
open scoped Topology

/-- Unequal heights are dense in the original guarded period-six slab.
At equal heights the approaching points change only the last coordinate of q. -/
theorem guard_subset_closure :
    {pq : Point × Point | Guard pq.1 pq.2} ⊆
      closure {pq : Point × Point | Guard pq.1 pq.2 ∧ pq.1 3 ≠ pq.2 3} := by
  rintro ⟨p, q⟩ hg
  by_cases he : p 3 = q 3
  · let path : ℝ → Point × Point := fun t => (p, Function.update q 3 t)
    have hc : Continuous path := continuous_const.prodMk (continuous_const.update 3 continuous_id)
    have hlim : Tendsto path (𝓝[>] (q 3)) (𝓝 (p, q)) := by
      have ht : Tendsto path (𝓝[>] (q 3)) (𝓝 (path (q 3))) :=
        hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [path, Function.update_eq_self] using ht
    have hq : 0 < q 3 ∧ q 3 < 4 := hg.2.1
    apply isClosed_closure.mem_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hq.2] with t ht
    apply subset_closure
    have hsep : p 3 ≠ Function.update q 3 t 3 := by
      rw [Function.update_self, he]
      exact ht.1.ne
    refine ⟨⟨hg.1, ?_, (guard_iff p _).mpr (Or.inr hsep)⟩, hsep⟩
    change 0 < Function.update q 3 t 3 ∧ Function.update q 3 t 3 < 4
    simpa only [Function.update_self] using And.intro (hq.1.trans ht.1) ht.2
  · exact subset_closure ⟨hg, he⟩

/-- Two continuous kernels agreeing at unequal heights agree everywhere on
the guarded slab, with an arbitrary Hausdorff target. -/
theorem eqOn_guard {E : Type*} [TopologicalSpace E] [T2Space E]
    {F G : Point × Point → E}
    (hF : ContinuousOn F {pq | Guard pq.1 pq.2})
    (hG : ContinuousOn G {pq | Guard pq.1 pq.2})
    (hsep : ∀ p q : Point, Guard p q → p 3 ≠ q 3 → F (p, q) = G (p, q)) :
    EqOn F G {pq | Guard pq.1 pq.2} := by
  have h : EqOn F G {pq : Point × Point | Guard pq.1 pq.2 ∧ pq.1 3 ≠ pq.2 3} :=
    fun ⟨p, q⟩ h => hsep p q h.1 h.2
  exact h.of_subset_closure hF hG (fun _ h => h.1) guard_subset_closure

end Input3GuardDensity
