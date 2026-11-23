import Input2AngularActionClass332
import Mathlib.Topology.Algebra.Support
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff ENNReal BigOperators
namespace Input2AngularCoreSubmodule336

theorem smooth_restriction_memLp (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f) :
    MemLp (fun n : Sphere3 => f (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) := by
  haveI : CompactSpace Sphere3 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc3) 1)
  have hcont : Continuous (fun n : Sphere3 => f (n : Euc3)) :=
    hf.continuous.comp continuous_subtype_val
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun n => hC n (Set.mem_univ n))

theorem represented_core_submodule :
    let sigmaPlus : Measure Sphere3 := ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    let admissible : (Euc3 → CValue) → Prop := fun f =>
      ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}
    ∃! C : Submodule ℂ (Lp CValue 2 sigmaPlus),
      ∀ x : Lp CValue 2 sigmaPlus,
        x ∈ C ↔ ∃ f : Euc3 → CValue, admissible f ∧
          ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2 sigmaPlus,
            hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x := by
  intro sigmaPlus admissible
  let C : Submodule ℂ (Lp CValue 2 sigmaPlus) :=
    { carrier := {x : Lp CValue 2 sigmaPlus |
        ∃ f : Euc3 → CValue, admissible f ∧
          ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2 sigmaPlus,
            hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x}
      zero_mem' := by
        refine ⟨0, ⟨contDiff_zero_fun, ?_⟩, smooth_restriction_memLp 0 contDiff_zero_fun, ?_⟩
        · rw [show (fun n : Sphere3 => (0 : Euc3 → CValue) (n : Euc3)) = 0 from rfl]
          simp [tsupport]
        · exact MemLp.toLp_zero _
      add_mem' := by
        rintro x y ⟨f, ⟨hf_smooth, hf_supp⟩, hf_mem, rfl⟩ ⟨g, ⟨hg_smooth, hg_supp⟩, hg_mem, rfl⟩
        refine ⟨f + g, ⟨hf_smooth.add hg_smooth, ?_⟩, hf_mem.add hg_mem, ?_⟩
        · exact tsupport_add.trans (Set.union_subset hf_supp hg_supp)
        · exact MemLp.toLp_add hf_mem hg_mem
      smul_mem' := by
        rintro c x ⟨f, ⟨hf_smooth, hf_supp⟩, hf_mem, rfl⟩
        refine ⟨c • f, ⟨hf_smooth.const_smul c, ?_⟩, hf_mem.const_smul c, ?_⟩
        · exact (tsupport_smul_subset_right (fun _ : Sphere3 => c)
            (fun n : Sphere3 => f (n : Euc3))).trans hf_supp
        · exact MemLp.toLp_const_smul c hf_mem }
  refine ⟨C, fun _ => Iff.rfl, ?_⟩
  intro C' hC'
  exact Submodule.ext hC'

end Input2AngularCoreSubmodule336
