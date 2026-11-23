import Input2SeparatedTestCore462
import Input2AngularActionClass332

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff BigOperators

namespace Input2SeparatedTestRep502

set_option maxHeartbeats 800000 in
theorem separated_test_rep (ξ τ : ℝ → ℝ) (G : Euc3 → CValue) {δ : ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hξs : tsupport ξ ⊆ Set.Ioo 0 1)
    (hδ : 0 < δ) (hδξ : ∀ b ∈ tsupport ξ, δ ≤ 1 - b ^ 2)
    (hτ : ContDiff ℝ ∞ τ) (hτ0 : ∀ s : ℝ, s ≤ δ / 2 → τ s = 0)
    (hτ1 : ∀ s : ℝ, δ ≤ s → τ s = 1)
    (hG : ContDiffOn ℝ ∞ G {x : Euc3 | 0 < x 0 ^ 2 + x 1 ^ 2})
    (C : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (B : C →ₗ[ℂ] C)
    (hBeval : ∀ (f : Euc3 → CValue),
      (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) →
      ∀ (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
          ((volume : Measure Euc3).toSphere.restrict
            {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
        (ho : MemLp (fun n : Sphere3 =>
          (∑ j : Fin 3,
            Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
              (fderiv ℝ f (n : Euc3)
                ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
          Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
            (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
              (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0)
              ((n : Euc3) 1) (f (n : Euc3))) - f (n : Euc3)) 2
          ((volume : Measure Euc3).toSphere.restrict
            {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})),
        ∃ hx : hi.toLp (fun n : Sphere3 => f (n : Euc3)) ∈ C,
          (B ⟨hi.toLp (fun n : Sphere3 => f (n : Euc3)), hx⟩ :
            Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) =
          ho.toLp (fun n : Sphere3 =>
            (∑ j : Fin 3,
              Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
                (fderiv ℝ f (n : Euc3)
                  ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
            Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
              (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
                (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0)
                ((n : Euc3) 1) (f (n : Euc3))) - f (n : Euc3))) :
    ∃ (w : C) (Yt : Euc3 → CValue), ContDiff ℝ ∞ Yt ∧
      (fun n : Sphere3 =>
          (τ ((n : Euc3) 0 ^ 2 + (n : Euc3) 1 ^ 2) * ξ ((n : Euc3) 2)) • G (n : Euc3))
        =ᵐ[(volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}]
        ⇑(w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) ∧
      (fun n : Sphere3 => Yt (n : Euc3))
        =ᵐ[(volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}]
        ⇑(B w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) ∧
      ∀ n : Sphere3, 0 < (n : Euc3) (2 : Fin 3) →
        Yt (n : Euc3) =
          (∑ j : Fin 3,
              Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
                (fderiv ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) (n : Euc3)
                  ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
            Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
              (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
                (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0)
                ((n : Euc3) 1)
                ((τ ((n : Euc3) 0 ^ 2 + (n : Euc3) 1 ^ 2) * ξ ((n : Euc3) 2)) • G (n : Euc3))) -
            (τ ((n : Euc3) 0 ^ 2 + (n : Euc3) 1 ^ 2) * ξ ((n : Euc3) 2)) • G (n : Euc3) := by
  let u : Euc3 → CValue := fun y => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y
  obtain ⟨⟨hsm, hsupp⟩, -⟩ :=
    Input2SeparatedTest433.separated_test_admissible ξ τ G hξ hξs hδ hδξ hτ hτ0 hτ1 hG
  have hi := Input2AngularCoreSubmodule336.smooth_restriction_memLp u hsm
  have ho := (Input2AngularActionClass332.full_action_class u hsm hsupp).1
  obtain ⟨hx, hB⟩ := hBeval u ⟨hsm, hsupp⟩ hi ho
  let w : C := ⟨hi.toLp _, hx⟩
  obtain ⟨Yt, hYt, _, hYeq⟩ :=
    Input2AngularFullRepresentative288.angular_full_action_representative u hsm hsupp
  refine ⟨w, Yt, hYt, hi.coeFn_toLp.symm, ?_, hYeq⟩
  change (fun n : Sphere3 => Yt (n : Euc3)) =ᵐ[_]
    ⇑(B ⟨hi.toLp _, hx⟩ : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
  rw [hB]
  filter_upwards [ho.coeFn_toLp,
    ae_restrict_mem Input2AngularActionClass332.measurableSet_pos_height] with n hn hcap
  exact (hYeq n hcap).trans hn.symm


end Input2SeparatedTestRep502
