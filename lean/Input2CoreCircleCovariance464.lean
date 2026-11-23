import Input2RepresentedAngularGraph336
import Input2ActionCovarianceDiff457

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra MeasureTheory
open scoped ContDiff BigOperators

namespace Input2CoreCircleCovariance464

set_option maxHeartbeats 800000 in
theorem core_operator_circle_covariance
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
    (rho : Sphere3 → Sphere3)
    (hrho : ∀ n : Sphere3,
      (rho n : Euc3) 0 = c * (n : Euc3) 0 + s * (n : Euc3) 1 ∧
      (rho n : Euc3) 1 = -(s * (n : Euc3) 0) + c * (n : Euc3) 1 ∧
      (rho n : Euc3) 2 = (n : Euc3) 2)
    (hmp : MeasurePreserving rho
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f)
    (hKf : tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    (g : Euc3 → CValue)
    (hg : ∀ y : Euc3, g y = W (f ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (![c * y 0 + s * y 1, -s * y 0 + c * y 1, y 2] : Fin 3 → ℝ))))
    (hgad : ContDiff ℝ ∞ g)
    (hKg : tsupport (fun n : Sphere3 => g (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    (hfi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hgi : MemLp (fun n : Sphere3 => g (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) :
    ∃ (hu : hfi.toLp (fun n : Sphere3 => f (n : Euc3)) ∈ C)
      (hx : hgi.toLp (fun n : Sphere3 => g (n : Euc3)) ∈ C),
      (((B ⟨hgi.toLp (fun n : Sphere3 => g (n : Euc3)), hx⟩ :
          Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
            {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) : Sphere3 → CValue)) =ᵐ[
        (volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}]
      fun n : Sphere3 => W (((B ⟨hfi.toLp (fun n : Sphere3 => f (n : Euc3)), hu⟩ :
          Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
            {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) : Sphere3 → CValue) (rho n)) := by
  have hof := (Input2AngularActionClass332.full_action_class f hf hKf).1
  have hog := (Input2AngularActionClass332.full_action_class g hgad hKg).1
  obtain ⟨hu, hBu⟩ := hBeval f ⟨hf, hKf⟩ hfi hof
  obtain ⟨hx, hBx⟩ := hBeval g ⟨hgad, hKg⟩ hgi hog
  refine ⟨hu, hx, ?_⟩
  rw [hBx, hBu]
  have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp hof.coeFn_toLp
  filter_upwards [hog.coeFn_toLp, hcomp] with n hn hfn
  dsimp only [Function.comp_def] at hfn
  rw [hn, hfn]
  have hp0 : (n : Euc3) 0 = c * (rho n : Euc3) 0 - s * (rho n : Euc3) 1 := by
    rw [(hrho n).1, (hrho n).2.1]
    linear_combination -(n : Euc3) 0 * hcs
  have hp1 : (n : Euc3) 1 = s * (rho n : Euc3) 0 + c * (rho n : Euc3) 1 := by
    rw [(hrho n).1, (hrho n).2.1]
    linear_combination -(n : Euc3) 1 * hcs
  exact (Input2ActionCovarianceDiff457.action_covariance_of_differentiable
    c s hcs D hD Gr hGr W hWc hprin hpot f (rho n : Euc3)
    (hf.differentiable (by simp) _) g hg (n : Euc3)
    hp0 hp1 (hrho n).2.2.symm).2

end Input2CoreCircleCovariance464
