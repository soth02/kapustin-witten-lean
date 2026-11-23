import Input2HpairExtend502
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Input2HpairBoundary1507
theorem constant_test_nonmember :
    ¬ tsupport (fun _ : ℝ => (1 : ℝ)) ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro h
  have h0 : (0 : ℝ) ∈ tsupport (fun _ : ℝ => (1 : ℝ)) :=
    subset_closure (by simp [Function.support])
  have := (h h0).1
  exact (lt_irrefl (0 : ℝ)) this

theorem boundary_values (ξ : ℝ → ℝ) (hs : tsupport ξ ⊆ Set.Ioo (0 : ℝ) 1) :
    ξ 0 = 0 ∧ deriv ξ 0 = 0 ∧ ξ 1 = 0 ∧ deriv ξ 1 = 0 := by
  have hz : ∀ b, b ∉ Set.Ioo (0 : ℝ) 1 → ξ b = 0 ∧ deriv ξ b = 0 := by
    intro b hb
    have hbs : b ∉ tsupport ξ := fun h => hb (hs h)
    exact ⟨image_eq_zero_of_nmem_tsupport hbs,
      Function.nmem_support.mp (fun hd => hbs (support_deriv_subset hd))⟩
  exact ⟨(hz 0 (by simp)).1, (hz 0 (by simp)).2,
    (hz 1 (by simp)).1, (hz 1 (by simp)).2⟩
end Input2HpairBoundary1507
