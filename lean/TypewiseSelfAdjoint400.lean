import OrbitComplete
import CircleDeficiency1416
import DeficiencyTheorem1417

set_option autoImplicit false

open scoped InnerProductSpace

namespace Input2TypewiseSelfAdjoint400

theorem isSelfAdjoint_of_typewise_plus_defect_zero
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : Submodule ℂ H) (B : C →ₗ[ℂ] C)
    (S : H →ₗ.[ℂ] H) (hSd : Dense (S.domain : Set H)) (hSc : S.IsClosed)
    (hSs : S.IsFormalAdjoint S)
    (hadj : ∀ x : S.adjoint.domain, CirclePairing1416.Pairing C B (x : H) (S.adjoint x))
    (hadj' : ∀ x y : H, CirclePairing1416.Pairing C B x y →
      ∃ hx : x ∈ S.adjoint.domain, S.adjoint ⟨x, hx⟩ = y)
    (U : ℝ → H →L[ℂ] H)
    (hc : ∀ x : H, Continuous (fun s : ℝ => U s x))
    (hd : ∀ (s : ℝ) (a b : H), ⟪U s a, b⟫_ℂ = ⟪a, U (-s) b⟫_ℂ)
    (hper : ∀ s : ℝ, U (s + 2 * Real.pi) = U s)
    (hadd : ∀ (s t : ℝ) (x : H), U (s + t) x = U s (U t x))
    (hzero : U 0 = ContinuousLinearMap.id ℂ H)
    (hp : ∀ (s : ℝ) (u : H), u ∈ C → U s u ∈ C)
    (hb : ∀ (s : ℝ) (u : C), (B ⟨U s u, hp s u u.property⟩ : H) = U s (B u))
    (G : H →L[ℂ] H) (hGG : ∀ x : H, G (G x) = -x)
    (hGi : ∀ a b : H, ⟪G a, G b⟫_ℂ = ⟪a, b⟫_ℂ)
    (hGC : ∀ u : C, G (u : H) ∈ C)
    (hGB : ∀ u : C, (B ⟨G (u : H), hGC u⟩ : H) = -G (B u))
    (htype : ∀ (k : ℤ) (x : H), CirclePairing1416.Pairing C B x (Complex.I • x) →
      (∀ t : ℝ, U t x = CirclePairing1416.phase k t • x) → x = 0) :
    IsSelfAdjoint S := by
  have hplus : ∀ x : H, CirclePairing1416.Pairing C B x (Complex.I • x) → x = 0 := by
    intro x hx
    apply CircleComplete.orbit_complete U hc hper hzero x
    intro k
    have hz := htype k (CirclePairing1416.project U k x)
      (CirclePairing1416.deficiency_plus U hc hd C B hp hb x hx k)
      (fun t => CirclePairing1416.project_equivariant U hc hper hadd k t x)
    have he : ∀ s : ℝ, CirclePairing1416.phase (-k) s =
        Complex.exp (-(k : ℂ) * Complex.I * s) := by
      intro s
      unfold CirclePairing1416.phase
      congr 1
      push_cast
      ring
    simpa only [CirclePairing1416.project, he] using hz
  have hsk : ∀ a b : H, ⟪a, G b⟫_ℂ = -⟪G a, b⟫_ℂ := by
    intro a b
    have hh := hGi (G a) b
    rw [hGG, inner_neg_left] at hh
    simpa only [neg_neg] using congrArg Neg.neg hh
  have hminus : ∀ x : H, CirclePairing1416.Pairing C B x (-Complex.I • x) → x = 0 := by
    intro x hx
    have hg : CirclePairing1416.Pairing C B (G x) (Complex.I • G x) := by
      intro u
      calc
        ⟪(B u : H), G x⟫_ℂ = -⟪G (B u : H), x⟫_ℂ := hsk _ _
        _ = ⟪(B ⟨G (u : H), hGC u⟩ : H), x⟫_ℂ := by rw [hGB, inner_neg_left]
        _ = ⟪G (u : H), -Complex.I • x⟫_ℂ := hx _
        _ = ⟪(u : H), Complex.I • G x⟫_ℂ := by
          rw [inner_smul_right, inner_smul_right, hsk]
          ring
    have hz := hplus (G x) hg
    have hh := hGG x
    rw [hz, map_zero] at hh
    exact neg_eq_zero.mp hh.symm
  apply Deficiency1417.isSelfAdjoint_of_closed_deficiency_zero S hSd hSc hSs
  · intro x hx
    apply hplus (x : H)
    simpa only [hx] using hadj x
  · intro x hx
    apply hminus (x : H)
    simpa only [hx] using hadj x

end Input2TypewiseSelfAdjoint400
