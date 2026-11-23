import SphereFlow402
import RotationFamily402
import FibreRotationGroup1445
import RotationIsometry1435

set_option autoImplicit false

open MeasureTheory Metric
open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269

namespace Input2CircleFields445

theorem literal_circle_fields
    (Dt : ℝ → Vec → Vec)
    (hDt : ∀ (t : ℝ) (v : Vec), Dt t v = ![v 0,
      (Real.cos t ^ 2 - Real.sin t ^ 2) * v 1 - (2 * Real.sin t * Real.cos t) * v 2,
      (2 * Real.sin t * Real.cos t) * v 1 + (Real.cos t ^ 2 - Real.sin t ^ 2) * v 2])
    (Gt : ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGt : ∀ (t : ℝ) (w : Fin 8 → Vec), Gt t w = ![Dt t (w 0),
      Dt t (Real.cos t • w 1 - Real.sin t • w 2), Dt t (Real.sin t • w 1 + Real.cos t • w 2),
      Dt t (w 3), Dt t (w 4),
      Dt t (Real.cos t • w 5 - Real.sin t • w 6), Dt t (Real.sin t • w 5 + Real.cos t • w 6),
      Dt t (w 7)])
    (hWcont : ∀ W : ℝ → CValue →L[ℂ] CValue,
      (∀ (t : ℝ) (z : CValue), W t z = KWPairPrincipal314.complexify
        (Gt t (KWPairPrincipal314.reSlots z)) (Gt t (KWPairPrincipal314.imSlots z))) →
      Continuous W) :
    ∃ (rhoc : ℝ → C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (W : ℝ → CValue →L[ℂ] CValue),
      Continuous rhoc ∧
      (∀ s : ℝ, MeasurePreserving (rhoc s)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})) ∧
      (∀ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, rhoc 0 n = n) ∧
      (∀ (s t : ℝ) (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), rhoc (s + t) n = rhoc t (rhoc s n)) ∧
      (∀ (s : ℝ) (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), rhoc (s + 2 * Real.pi) n = rhoc s n) ∧
      (∀ (s : ℝ) (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (rhoc s n : EuclideanSpace ℝ (Fin 3)) (0 : Fin 3) =
            Real.cos s * (n : EuclideanSpace ℝ (Fin 3)) (0 : Fin 3) +
              Real.sin s * (n : EuclideanSpace ℝ (Fin 3)) (1 : Fin 3) ∧
        (rhoc s n : EuclideanSpace ℝ (Fin 3)) (1 : Fin 3) =
            -(Real.sin s * (n : EuclideanSpace ℝ (Fin 3)) (0 : Fin 3)) +
              Real.cos s * (n : EuclideanSpace ℝ (Fin 3)) (1 : Fin 3) ∧
        (rhoc s n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3) = (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)) ∧
      (∀ (s : ℝ) (z : CValue), W s z = KWPairPrincipal314.complexify
        (Gt s (KWPairPrincipal314.reSlots z)) (Gt s (KWPairPrincipal314.imSlots z))) ∧
      (∀ (s : ℝ) (z : CValue), ‖W s z‖ = ‖z‖) ∧
      W 0 = ContinuousLinearMap.id ℂ CValue ∧
      (∀ s t : ℝ, W (s + t) = (W s).comp (W t)) ∧
      (∀ s : ℝ, W (s + 2 * Real.pi) = W s) ∧
      Continuous W := by
  obtain ⟨R, hRc, hRadd, hRper, hR0, hRcont⟩ := Input2PolarRotation402.polar_rotation_isometries
  obtain ⟨ρ, hρR, hρc, hρmp, _hρadd, hρadd', hρper, hρ0⟩ :=
    Input2PolarRotation402.polar_rotation_sphere_flow R (fun θ x => (hRc θ x).2.2) hRadd hRper
      hR0 hRcont
  obtain ⟨W, hW, hW0, hWadd, hWper⟩ := Input2FibreRotation410.fibre_rotation_group Dt hDt Gt hGt
  refine ⟨fun s => ρ (-s), W, hρc.comp continuous_neg, fun s => hρmp (-s), ?_, ?_, ?_, ?_, hW,
    ?_, hW0, hWadd, hWper, hWcont W hW⟩
  · intro n
    show ρ (-0) n = n
    rw [neg_zero]
    exact hρ0 n
  · intro s t n
    show ρ (-(s + t)) n = ρ (-t) (ρ (-s) n)
    rw [neg_add]
    exact hρadd' (-s) (-t) n
  · intro s n
    show ρ (-(s + 2 * Real.pi)) n = ρ (-s) n
    have h := hρper (-(s + 2 * Real.pi)) n
    rw [show -(s + 2 * Real.pi) + 2 * Real.pi = -s by ring] at h
    exact h.symm
  · intro s n
    show (ρ (-s) n : EuclideanSpace ℝ (Fin 3)) (0 : Fin 3) = _ ∧
      (ρ (-s) n : EuclideanSpace ℝ (Fin 3)) (1 : Fin 3) = _ ∧
      (ρ (-s) n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3) = _
    obtain ⟨h0, h1, h2⟩ := hRc (-s) (n : EuclideanSpace ℝ (Fin 3))
    rw [Real.cos_neg, Real.sin_neg] at h0 h1
    rw [hρR (-s) n]
    refine ⟨?_, ?_, h2⟩
    · rw [h0]; ring
    · rw [h1]; ring
  · intro s z
    rw [hW]
    exact Input2FibreRotation410.fibre_rotation_norm Dt hDt Gt hGt s z


end Input2CircleFields445
