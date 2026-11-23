import Input2ClosureAdjoint479
import CirclePairing1416

set_option autoImplicit false

open scoped InnerProductSpace

namespace Input2CircleSPackage479

theorem circle_S_package {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (C : Submodule ℂ H) (hC : Dense (C : Set H)) (B : C →ₗ[ℂ] C)
    (hBs : ∀ u v : C, ⟪(B u : H), (v : H)⟫_ℂ = ⟪(u : H), (B v : H)⟫_ℂ) :
    ∃ S : H →ₗ.[ℂ] H, Dense (S.domain : Set H) ∧ S.IsClosed ∧ S.IsFormalAdjoint S ∧
      (∀ x : S.adjoint.domain, CirclePairing1416.Pairing C B (x : H) (S.adjoint x)) ∧
      (∀ x y : H, CirclePairing1416.Pairing C B x y →
        ∃ hx : x ∈ S.adjoint.domain, S.adjoint ⟨x, hx⟩ = y) := by
  let T : H →ₗ.[ℂ] H := ⟨C, C.subtype ∘ₗ B⟩
  have hTd : Dense (T.domain : Set H) := hC
  -- symmetry of `B` on the core is formal self-adjointness of `T`
  have hsym : T.IsFormalAdjoint T := fun x y => hBs x y
  have hle : T ≤ T.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint hTd hsym
  have hTadjc : T.adjoint.IsClosed := Input2AdjointGraph479.adjoint_isClosed T hTd
  have hTc : T.IsClosable := hTadjc.isClosable.leIsClosable hle
  have hSd : Dense (T.closure.domain : Set H) := hTd.mono (LinearPMap.le_closure T).1
  have hadjS : T.closure.adjoint = T.adjoint :=
    Input2ClosureAdjoint479.closure_adjoint_eq T hTd hTc
  -- the closure stays below the closed extension `T.adjoint`
  have hSle : T.closure ≤ T.adjoint := by
    apply LinearPMap.le_of_le_graph
    rw [← hTc.graph_closure_eq_closure_graph]
    exact Submodule.topologicalClosure_minimal _ (LinearPMap.le_graph_of_le hle) hTadjc
  -- transport of the domain witness and value along an equality of partial maps
  have key : ∀ f g : H →ₗ.[ℂ] H, f = g →
      ∀ x : f.domain, ∃ hx : (x : H) ∈ g.domain, g ⟨x, hx⟩ = f x := by
    rintro f g rfl x
    exact ⟨x.2, rfl⟩
  refine ⟨T.closure, hSd, hTc.closure_isClosed, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨hx', hx'v⟩ := key _ _ hadjS.symm ⟨(x : H), hSle.1 x.2⟩
    have hv : T.closure x = T.closure.adjoint ⟨(x : H), hx'⟩ :=
      (hSle.2 (x := x) (y := ⟨(x : H), hSle.1 x.2⟩) rfl).trans hx'v.symm
    rw [hv]
    exact LinearPMap.adjoint_isFormalAdjoint hSd ⟨(x : H), hx'⟩ y
  · intro x
    exact (Input2AdjointGraph479.pairing_iff_adjoint C hC B x (T.closure.adjoint x)).mpr
      (key _ _ hadjS x)
  · intro x y hxy
    obtain ⟨hx, hxy'⟩ := (Input2AdjointGraph479.pairing_iff_adjoint C hC B x y).mp hxy
    obtain ⟨hx', hx'v⟩ := key T.adjoint T.closure.adjoint hadjS.symm ⟨x, hx⟩
    exact ⟨hx', hx'v.trans hxy'⟩

end Input2CircleSPackage479
