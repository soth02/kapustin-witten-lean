import KWCircleAdjoint464
import TypewiseSelfAdjoint400

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace

namespace KWCircleAdjointConsumer464

/-- The `hd` premise of the typewise theorem, literally, for `H := Lp F 2 μ`, `U := D.U`. -/
theorem hd_of_datum {X F : Type} [MeasurableSpace X] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (μ : Measure X) (D : KWCircle.Datum (F := F) μ) :
    ∀ (s : ℝ) (a b : Lp F 2 μ), ⟪D.U s a, b⟫_ℂ = ⟪a, D.U (-s) b⟫_ℂ :=
  KWCircleAdjoint464.circle_U_adjoint μ D

/-- The typewise theorem applied to a circle datum, with `hd`, `hper`, `hadd`, `hzero`
discharged; every other premise is retained (`CompleteSpace F` makes `L²` complete). -/
theorem isSelfAdjoint_of_datum {X F : Type} [MeasurableSpace X] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (μ : Measure X)
    (D : KWCircle.Datum (F := F) μ)
    (C : Submodule ℂ (Lp F 2 μ)) (B : C →ₗ[ℂ] C)
    (S : Lp F 2 μ →ₗ.[ℂ] Lp F 2 μ) (hSd : Dense (S.domain : Set (Lp F 2 μ)))
    (hSc : S.IsClosed) (hSs : S.IsFormalAdjoint S)
    (hadj : ∀ x : S.adjoint.domain,
      CirclePairing1416.Pairing C B (x : Lp F 2 μ) (S.adjoint x))
    (hadj' : ∀ x y : Lp F 2 μ, CirclePairing1416.Pairing C B x y →
      ∃ hx : x ∈ S.adjoint.domain, S.adjoint ⟨x, hx⟩ = y)
    (hc : ∀ x : Lp F 2 μ, Continuous (fun s : ℝ => D.U s x))
    (hp : ∀ (s : ℝ) (u : Lp F 2 μ), u ∈ C → D.U s u ∈ C)
    (hb : ∀ (s : ℝ) (u : C), (B ⟨D.U s u, hp s u u.property⟩ : Lp F 2 μ) = D.U s (B u))
    (G : Lp F 2 μ →L[ℂ] Lp F 2 μ) (hGG : ∀ x : Lp F 2 μ, G (G x) = -x)
    (hGi : ∀ a b : Lp F 2 μ, ⟪G a, G b⟫_ℂ = ⟪a, b⟫_ℂ)
    (hGC : ∀ u : C, G (u : Lp F 2 μ) ∈ C)
    (hGB : ∀ u : C, (B ⟨G (u : Lp F 2 μ), hGC u⟩ : Lp F 2 μ) = -G (B u))
    (htype : ∀ (k : ℤ) (x : Lp F 2 μ), CirclePairing1416.Pairing C B x (Complex.I • x) →
      (∀ t : ℝ, D.U t x = CirclePairing1416.phase k t • x) → x = 0) :
    IsSelfAdjoint S :=
  Input2TypewiseSelfAdjoint400.isSelfAdjoint_of_typewise_plus_defect_zero C B S hSd hSc hSs
    hadj hadj' D.U hc (hd_of_datum μ D) D.period_U
    (fun s t x => by rw [D.add_U, ContinuousLinearMap.comp_apply]) D.zero_U hp hb
    G hGG hGi hGC hGB htype

end KWCircleAdjointConsumer464
