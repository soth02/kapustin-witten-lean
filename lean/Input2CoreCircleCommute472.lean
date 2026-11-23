import Input2CoreCircleCovariance464
import Input2CircleRotatedField464

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra MeasureTheory
open scoped ContDiff BigOperators

namespace Input2CoreCircleCommute472

private theorem represented_action (mu : Measure Sphere3)
    (f g : Euc3 → CValue)
    (hfi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2 mu)
    (hgi : MemLp (fun n : Sphere3 => g (n : Euc3)) 2 mu)
    (rho : Sphere3 → Sphere3) (hmp : MeasurePreserving rho mu mu)
    (W : CValue →L[ℂ] CValue) (U0 : Lp CValue 2 mu →L[ℂ] Lp CValue 2 mu)
    (hU0 : ∀ v : Lp CValue 2 mu, U0 v =ᵐ[mu] fun n => W (v (rho n)))
    (hrep : ∀ n : Sphere3, g (n : Euc3) = W (f (rho n : Euc3)))
    (u : Lp CValue 2 mu) (hfu : hfi.toLp (fun n : Sphere3 => f (n : Euc3)) = u) :
    U0 u = hgi.toLp (fun n : Sphere3 => g (n : Euc3)) := by
  apply Lp.ext
  have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp hfi.coeFn_toLp
  filter_upwards [hU0 u, hcomp, hgi.coeFn_toLp] with n hn hfn hgn
  dsimp only [Function.comp_def] at hfn
  rw [hn, ← hfu, hfn, hgn, hrep n]

set_option maxHeartbeats 800000 in
theorem core_circle_commute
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
                ((n : Euc3) 1) (f (n : Euc3))) - f (n : Euc3)))
    (hC : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
      x ∈ C ↔ ∃ f : Euc3 → CValue,
        (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) ∧
        ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
            ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
          hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (W : CValue →L[ℂ] CValue)
    (hWc : ∀ z : CValue, W z = KWPairPrincipal314.complexify
      (Gr (KWPairPrincipal314.reSlots z)) (Gr (KWPairPrincipal314.imSlots z)))
    (hprin : ∀ z : CValue,
      W (KWPairPrincipal314.principal 0 z) =
          (c : ℂ) • KWPairPrincipal314.principal 0 (W z) +
            (s : ℂ) • KWPairPrincipal314.principal 1 (W z) ∧
      W (KWPairPrincipal314.principal 1 z) =
          -(s : ℂ) • KWPairPrincipal314.principal 0 (W z) +
            (c : ℂ) • KWPairPrincipal314.principal 1 (W z) ∧
      W (KWPairPrincipal314.principal 2 z) = KWPairPrincipal314.principal 2 (W z))
    (hpot : ∀ (a b e g2 h p q : ℝ) (z : CValue),
      Input2ChargeOnePotentialClifford269.complexPot ![c * a - s * b, s * a + c * b, e] g2 h
          (c * p - s * q) (s * p + c * q) (W z) =
        W (Input2ChargeOnePotentialClifford269.complexPot ![a, b, e] g2 h p q z))
    (rho : Sphere3 → Sphere3) (hrhoc : Continuous rho)
    (hrho : ∀ n : Sphere3,
      (rho n : Euc3) 0 = c * (n : Euc3) 0 + s * (n : Euc3) 1 ∧
      (rho n : Euc3) 1 = -(s * (n : Euc3) 0) + c * (n : Euc3) 1 ∧
      (rho n : Euc3) 2 = (n : Euc3) 2)
    (hmp : MeasurePreserving rho
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (U0 : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) →L[ℂ]
      Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hU0 : ∀ f : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
      U0 f =ᵐ[(volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}] fun x => W (f (rho x)))
    (hp0 : ∀ u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}), u ∈ C → U0 u ∈ C) :
    ∀ u : C, (B ⟨U0 u, hp0 u u.property⟩ : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) = U0 (B u) := by
  intro u
  obtain ⟨f, ⟨hf, hKf⟩, hfi, hfu⟩ := (hC u).mp u.property
  let g : Euc3 → CValue := fun y => W (f ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
    (![c * y 0 + s * y 1, -s * y 0 + c * y 1, y 2] : Fin 3 → ℝ)))
  obtain ⟨hgad, hKg, hrep⟩ := Input2CircleRotatedField464.rotated_field_admissible
    c s rho hrhoc hrho W f hf hKf g (fun _ => rfl)
  have hgi := Input2AngularCoreSubmodule336.smooth_restriction_memLp g hgad
  have heq : U0 u = hgi.toLp (fun n : Sphere3 => g (n : Euc3)) := by
    exact represented_action _ f g hfi hgi rho hmp W U0 hU0 hrep u hfu
  obtain ⟨hu, hx, hcov⟩ := Input2CoreCircleCovariance464.core_operator_circle_covariance
    C B hBeval c s hcs D hD Gr hGr W hWc hprin hpot rho hrho hmp
    f hf hKf g (fun _ => rfl) hgad hKg hfi hgi
  have hu_eq : (⟨hfi.toLp (fun n : Sphere3 => f (n : Euc3)), hu⟩ : C) = u :=
    Subtype.ext hfu
  have hx_eq : (⟨U0 u, hp0 u u.property⟩ : C) =
      ⟨hgi.toLp (fun n : Sphere3 => g (n : Euc3)), hx⟩ := Subtype.ext heq
  have hquot := Lp.ext (hcov.trans (hU0 (B ⟨hfi.toLp (fun n : Sphere3 => f (n : Euc3)), hu⟩)).symm)
  exact (congrArg (fun v : C => (B v : Lp CValue 2
    ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))) hx_eq).trans
    (hquot.trans (congrArg (fun v : C => U0 (B v)) hu_eq))

end Input2CoreCircleCommute472
