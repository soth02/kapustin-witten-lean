import Input2CircleSPackage479
import KWCircleAdjointConsumer464

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace

namespace Input2CoreClosureSA538

/-- The body of `Input2CircleSPackage479.circle_S_package` (spackage-1492, lines 17-50) re-run
with `T := ⟨C, C.subtype ∘ₗ B⟩` explicit and `S := T.closure` named: closability of `T` and the
five `S` premises of `KWCircleAdjointConsumer464.isSelfAdjoint_of_datum` for `T.closure`. -/
theorem closure_S_package {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (C : Submodule ℂ H) (hC : Dense (C : Set H)) (B : C →ₗ[ℂ] C)
    (hBs : ∀ u v : C, ⟪(B u : H), (v : H)⟫_ℂ = ⟪(u : H), (B v : H)⟫_ℂ) :
    ({ domain := C, toFun := C.subtype ∘ₗ B } : H →ₗ.[ℂ] H).IsClosable ∧
      Dense (({ domain := C, toFun := C.subtype ∘ₗ B } : H →ₗ.[ℂ] H).closure.domain : Set H) ∧
      ({ domain := C, toFun := C.subtype ∘ₗ B } : H →ₗ.[ℂ] H).closure.IsClosed ∧
      ({ domain := C, toFun := C.subtype ∘ₗ B } : H →ₗ.[ℂ] H).closure.IsFormalAdjoint
        ({ domain := C, toFun := C.subtype ∘ₗ B } : H →ₗ.[ℂ] H).closure ∧
      (∀ x : ({ domain := C, toFun := C.subtype ∘ₗ B } : H →ₗ.[ℂ] H).closure.adjoint.domain,
        CirclePairing1416.Pairing C B (x : H)
          (({ domain := C, toFun := C.subtype ∘ₗ B } : H →ₗ.[ℂ] H).closure.adjoint x)) ∧
      (∀ x y : H, CirclePairing1416.Pairing C B x y →
        ∃ hx : x ∈ ({ domain := C, toFun := C.subtype ∘ₗ B } : H →ₗ.[ℂ] H).closure.adjoint.domain,
          ({ domain := C, toFun := C.subtype ∘ₗ B } : H →ₗ.[ℂ] H).closure.adjoint ⟨x, hx⟩ = y) := by
  set T : H →ₗ.[ℂ] H := { domain := C, toFun := C.subtype ∘ₗ B } with hTdef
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
  refine ⟨hTc, hSd, hTc.closure_isClosed, ?_, ?_, ?_⟩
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

theorem closure_isSelfAdjoint {X F : Type} [MeasurableSpace X] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (μ : Measure X)
    (D : KWCircle.Datum (F := F) μ)
    (C : Submodule ℂ (Lp F 2 μ)) (hC : Dense (C : Set (Lp F 2 μ))) (B : C →ₗ[ℂ] C)
    (hBs : ∀ u v : C, ⟪(B u : Lp F 2 μ), (v : Lp F 2 μ)⟫_ℂ = ⟪(u : Lp F 2 μ), (B v : Lp F 2 μ)⟫_ℂ)
    (hc : ∀ x : Lp F 2 μ, Continuous (fun s : ℝ => D.U s x))
    (hp : ∀ (s : ℝ) (u : Lp F 2 μ), u ∈ C → D.U s u ∈ C)
    (hb : ∀ (s : ℝ) (u : C), (B ⟨D.U s u, hp s u u.property⟩ : Lp F 2 μ) = D.U s (B u))
    (G : Lp F 2 μ →L[ℂ] Lp F 2 μ) (hGG : ∀ x : Lp F 2 μ, G (G x) = -x)
    (hGi : ∀ a b : Lp F 2 μ, ⟪G a, G b⟫_ℂ = ⟪a, b⟫_ℂ)
    (hGC : ∀ u : C, G (u : Lp F 2 μ) ∈ C)
    (hGB : ∀ u : C, (B ⟨G (u : Lp F 2 μ), hGC u⟩ : Lp F 2 μ) = -G (B u))
    (htype : ∀ (k : ℤ) (x : Lp F 2 μ), CirclePairing1416.Pairing C B x (Complex.I • x) →
      (∀ t : ℝ, D.U t x = CirclePairing1416.phase k t • x) → x = 0) :
    ({ domain := C, toFun := C.subtype ∘ₗ B } : Lp F 2 μ →ₗ.[ℂ] Lp F 2 μ).IsClosable ∧
      IsSelfAdjoint ({ domain := C, toFun := C.subtype ∘ₗ B } :
        Lp F 2 μ →ₗ.[ℂ] Lp F 2 μ).closure := by
  obtain ⟨hTc, hSd, hSc, hSs, hadj, hadj'⟩ := closure_S_package C hC B hBs
  exact ⟨hTc, KWCircleAdjointConsumer464.isSelfAdjoint_of_datum μ D C B _ hSd hSc hSs hadj hadj'
    hc hp hb G hGG hGi hGC hGB htype⟩

end Input2CoreClosureSA538
