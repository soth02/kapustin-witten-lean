import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped ComplexConjugate ComplexInnerProductSpace
namespace Deficiency1417
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def shift (S : H →ₗ.[ℂ] H) (c : ℂ) : S.domain →ₗ[ℂ] H :=
  S.toFun - c • S.domain.subtype

theorem annihilator_eq_defect (S : H →ₗ.[ℂ] H)
    (hd : Dense (S.domain : Set H)) (c : ℂ) (z : H) :
    (∀ w : S.domain, ⟪z, shift S c w⟫ = 0) ↔
    ∃ hz : z ∈ S.adjoint.domain, S.adjoint ⟨z, hz⟩ = conj c • z := by
  have pair : (∀ w : S.domain, ⟪z, shift S c w⟫ = 0) ↔
      (∀ w : S.domain, ⟪conj c • z, (w : H)⟫ = ⟪z, S w⟫) := by
    simp only [shift, LinearMap.sub_apply, LinearMap.smul_apply,
      Submodule.subtype_apply, inner_sub_right, inner_smul_right,
      inner_smul_left, map_star, starRingEnd_apply, star_star]
    exact forall_congr' fun w => sub_eq_zero.trans eq_comm
  rw [pair]
  constructor
  · intro h
    have hz := LinearPMap.mem_adjoint_domain_of_exists z ⟨conj c • z, h⟩
    exact ⟨hz, LinearPMap.adjoint_apply_eq hd ⟨z, hz⟩ h⟩
  · rintro ⟨hz, h⟩ w
    rw [← h]
    exact LinearPMap.adjoint_isFormalAdjoint hd ⟨z, hz⟩ w

theorem selfAdjoint_of_shift_surjective (S : H →ₗ.[ℂ] H)
    (hd : Dense (S.domain : Set H)) (hs : S.IsFormalAdjoint S) (c : ℂ)
    (hr : Function.Surjective (shift S c))
    (hk : ∀ x : S.adjoint.domain, S.adjoint x = c • (x : H) → (x : H) = 0) :
    IsSelfAdjoint S := by
  have hle : S ≤ S.adjoint := hs.le_adjoint hd
  rw [LinearPMap.isSelfAdjoint_def]
  apply (LinearPMap.eq_of_le_of_domain_eq hle ?_).symm
  apply le_antisymm hle.1
  intro x hx
  obtain ⟨w, hw⟩ := hr (S.adjoint ⟨x, hx⟩ - c • x)
  let wa : S.adjoint.domain := ⟨w, hle.1 w.property⟩
  have hwa : S.adjoint wa = S w := (hle.2 (x := w) (y := wa) rfl).symm
  have he : S.adjoint (⟨x, hx⟩ - wa) = c • ((⟨x, hx⟩ - wa : S.adjoint.domain) : H) := by
    change S.adjoint.toFun (⟨x, hx⟩ - wa) = _
    rw [S.adjoint.toFun.map_sub]
    change S.adjoint ⟨x, hx⟩ - S.adjoint wa = _
    rw [hwa]
    change S.adjoint ⟨x, hx⟩ - S w = c • (x - (w : H))
    rw [smul_sub]
    change S w - c • (w : H) = S.adjoint ⟨x, hx⟩ - c • x at hw
    rw [← eq_sub_iff_add_eq.mp hw]
    abel
  have hz := hk (⟨x, hx⟩ - wa) he
  have hxw : x = (w : H) := sub_eq_zero.mp hz
  exact hxw ▸ w.property

end Deficiency1417

