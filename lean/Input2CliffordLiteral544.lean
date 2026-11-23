import Input2CliffordClosure539
import Input2RepresentedCoreGamma376

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace

namespace Input2CliffordLiteral544

theorem literal_clifford_closure :
    let sigmaPlus : Measure Sphere3 :=
      (volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}
    let K := Lp CValue 2 sigmaPlus
    let admissible : (Euc3 → CValue) → Prop := fun f =>
      ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}
    let action : (Euc3 → CValue) → Euc3 → CValue := fun h q =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
          (fderiv ℝ h q
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => q j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
          ((q 2)⁻¹ + q 2) ((q 2)⁻¹) (q 0) (q 1) (h q)) - h q
    ∀ (C : Submodule ℂ K)
      (hC : ∀ x : K, x ∈ C ↔
        ∃ f : Euc3 → CValue, admissible f ∧
          ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2 sigmaPlus,
            hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x)
      (B : C →ₗ[ℂ] C)
      (hBeval : ∀ (f : Euc3 → CValue), admissible f →
        ∀ (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2 sigmaPlus)
          (ho : MemLp (fun n : Sphere3 => action f (n : Euc3)) 2 sigmaPlus),
          ∃ hx : hi.toLp (fun n : Sphere3 => f (n : Euc3)) ∈ C,
            (B ⟨hi.toLp (fun n : Sphere3 => f (n : Euc3)), hx⟩ : K) =
              ho.toLp (fun n : Sphere3 => action f (n : Euc3))),
      let T : K →ₗ.[ℂ] K := { domain := C, toFun := C.subtype ∘ₗ B }
      let G : K →L[ℂ] K :=
        (Input2ActualGammaL2Isometry998.gammaL2Equiv998 :
          K ≃ₗᵢ[ℂ] K).toContinuousLinearEquiv.toContinuousLinearMap
      ∃ hGdom : ∀ v : T.closure.domain, G (v : K) ∈ T.closure.domain,
        ∀ v : T.closure.domain,
          T.closure ⟨G (v : K), hGdom v⟩ = -G (T.closure v) := by
  intro sigmaPlus K admissible action C hC B hBeval T G
  -- Accepted 376: both conjuncts at the same (C, hC, B, hBeval).
  obtain ⟨hGC0, hGB0⟩ :=
    Input2RepresentedCoreGamma376.represented_core_gamma376 C hC B hBeval
  -- The continuous-linear-map coercion of the 998 isometry is the isometry itself.
  have hGapp : ∀ x : K, G x = Input2ActualGammaL2Isometry998.gammaL2Equiv998 x := by
    intro x
    rfl
  -- Accepted 998: Γ ∘ Γ = -1, through `gammaL2Equiv998_apply`.
  have hGsq : ∀ x : K, G (G x) = -x := by
    intro x
    rw [hGapp, hGapp, Input2ActualGammaL2Isometry998.gammaL2Equiv998_apply,
      Input2ActualGammaL2Isometry998.gammaL2Equiv998_apply]
    exact Input2ActualGammaL2Isometry998.gammaL2Fun998_sq x
  -- 376 first conjunct, forward direction.
  have hGC : ∀ u : C, G (u : K) ∈ C := by
    intro u
    rw [hGapp]
    exact (hGC0 (u : K)).2 u.2
  -- 376 second conjunct; its witness `hu` equals `hGC u` by proof irrelevance.
  have hGB : ∀ u : C, (B ⟨G (u : K), hGC u⟩ : K) = -G (B u) := by
    intro u
    obtain ⟨hu, h⟩ := hGB0 u
    rw [hGapp (B u : K)]
    exact h
  by_cases hT : T.IsClosable
  · -- Closable case: accepted 539 `clifford_closure`, verbatim.
    exact Input2CliffordClosure539.clifford_closure C B hT G hGsq hGC hGB
  · -- Non-closable case: Mathlib `closure_def'` gives `T.closure = T`.
    have hcl : T.closure = T := LinearPMap.closure_def' hT
    rw [hcl]
    exact ⟨fun v => hGC v, fun v => hGB v⟩

end Input2CliffordLiteral544
