import ClosedRange1417

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace Deficiency1417
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem shifted_surjective_of_kernel_zero (S : H →ₗ.[ℂ] H)
    (hd : Dense (S.domain : Set H)) (hclosed : S.IsClosed) (hs : S.IsFormalAdjoint S)
    (c : ℂ) (hc : c.re = 0) (hne : c.im ≠ 0)
    (hk : ∀ x : S.adjoint.domain, S.adjoint x = conj c • (x : H) → (x : H) = 0) :
    ∀ y : H, ∃ w : S.domain, S w - c • (w : H) = y := by
  let R : Submodule ℂ H := LinearMap.range (shift S c)
  have hR : IsClosed (R : Set H) := shifted_range_closed S hclosed hs c hc hne
  letI : CompleteSpace R := hR.completeSpace_coe
  have ho : Rᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    have ha : ∀ w : S.domain, @inner ℂ H _ z (shift S c w) = 0 := by
      intro w
      exact (R.mem_orthogonal' z).mp hz _ ⟨w, rfl⟩
    obtain ⟨hz, he⟩ := (annihilator_eq_defect S hd c z).mp ha
    exact (Submodule.mem_bot ℂ).mpr (hk ⟨z, hz⟩ he)
  have ht : R = ⊤ := Submodule.orthogonal_eq_bot_iff.mp ho
  intro y
  have hy : y ∈ R := ht.symm ▸ Submodule.mem_top
  exact hy

theorem isSelfAdjoint_of_closed_deficiency_zero (S : H →ₗ.[ℂ] H)
    (hd : Dense (S.domain : Set H)) (hclosed : S.IsClosed) (hs : S.IsFormalAdjoint S)
    (hp : ∀ x : S.adjoint.domain, S.adjoint x = Complex.I • (x : H) → (x : H) = 0)
    (hm : ∀ x : S.adjoint.domain, S.adjoint x = -Complex.I • (x : H) → (x : H) = 0) :
    IsSelfAdjoint S := by
  apply selfAdjoint_of_shift_surjective S hd hs Complex.I
  · exact shifted_surjective_of_kernel_zero S hd hclosed hs Complex.I (by simp) (by simp)
      (by simpa using hm)
  · exact hp

end Deficiency1417
