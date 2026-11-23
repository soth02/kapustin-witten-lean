import KWBoxIteration
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

noncomputable section
open Set KWCoordinateLaplacian
open scoped ContDiff
namespace KWBoxLinear

private noncomputable def smoothRestrictions (n : ℕ) : Subalgebra ℝ (Field n) where
  carrier := {u | ∃ f : Point → ℝ, ContDiff ℝ ∞ f ∧ ∀ x : domain n, u x = f x}
  mul_mem' := by
    rintro _ _ ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨_,ha.mul hb,fun x => congrArg₂ (·*·) (ea x) (eb x)⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨_,ha.add hb,fun x => congrArg₂ (·+·) (ea x) (eb x)⟩
  algebraMap_mem' := fun r => ⟨fun _ => r,contDiff_const,fun _ => by simp⟩

private theorem separates (n : ℕ) : (smoothRestrictions n).SeparatesPoints := by
  intro x y h
  have pick (f : Point → ℝ) (hf : ContDiff ℝ ∞ f) (he : f x ≠ f y) :
      ∃ g ∈ (fun a : Field n => (a : domain n → ℝ)) '' (smoothRestrictions n : Set (Field n)), g x ≠ g y := by
    let g : Field n := ⟨fun z => f z,hf.continuous.comp continuous_subtype_val⟩
    exact ⟨_,⟨g,⟨f,hf,fun _ => rfl⟩,rfl⟩,he⟩
  by_cases hx : x.val.1 = y.val.1
  · by_cases hw : x.val.2.1 = y.val.2.1
    · apply pick (fun p => p.2.2) (contDiff_snd.comp contDiff_snd)
      exact fun hy => h (Subtype.ext (Prod.ext hx (Prod.ext hw hy)))
    · exact pick (fun p => p.2.1) (contDiff_fst.comp contDiff_snd) hw
  · exact pick (fun p => p.1) contDiff_fst hx

theorem dense_reg (n : ℕ) : Dense {u : Field n | Reg 1 u} := by
  intro u
  apply closure_mono (s := (smoothRestrictions n : Set (Field n))) _ (show u ∈ (smoothRestrictions n).topologicalClosure from
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ (separates n) _)
  rintro v ⟨f,hf,he⟩
  apply (hf.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).congr
  intro p hp
  rw [lift_mem v (interior_subset hp)]
  exact he ⟨p,interior_subset hp⟩

end KWBoxLinear
