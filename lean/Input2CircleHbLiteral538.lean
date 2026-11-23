import Input2HtypeLiteral521
import Input2CoreCircleCommute472
import PrincipalCovariance1434
import CValuePotentialCovariance1445

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269 MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace

namespace Input2CircleHbLiteral538

/-- Continuity of `D.rho s`, which `KWCircle.Datum` does not carry: the literal coordinate
triple `hrho` identifies `D.rho s` pointwise with the accepted continuous literal rotation
`rhoc s` of `Input2LiteralDatumFields515.literal_datum_fields`. -/
theorem rho_continuous
    (Dcs : ℝ → ℝ → Vec → Vec)
    (hDcs : ∀ (c s : ℝ) (v : Vec), Dcs c s v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Grcs : ℝ → ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGrcs : ∀ (c s : ℝ) (w : Fin 8 → Vec), Grcs c s w = ![Dcs c s (w 0),
      Dcs c s (c • w 1 - s • w 2), Dcs c s (s • w 1 + c • w 2), Dcs c s (w 3), Dcs c s (w 4),
      Dcs c s (c • w 5 - s • w 6), Dcs c s (s • w 5 + c • w 6), Dcs c s (w 7)])
    (Wcs : ℝ → ℝ → CValue → CValue)
    (hWcs : ∀ (c s : ℝ) (z : CValue), Wcs c s z = KWPairPrincipal314.complexify
      (Grcs c s (KWPairPrincipal314.reSlots z)) (Grcs c s (KWPairPrincipal314.imSlots z)))
    (D : KWCircle.Datum (F := CValue) ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hrho : ∀ (s : ℝ) (n : Sphere3), ((D.rho s n : Sphere3) : Euc3) =
      (_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.cos s * (n : Euc3) 0 + Real.sin s * (n : Euc3) 1,
          -(Real.sin s * (n : Euc3) 0) + Real.cos s * (n : Euc3) 1, (n : Euc3) 2])
    (s : ℝ) : Continuous (D.rho s) := by
  obtain ⟨rhoc, _W, _hc, _hm, _h0, _hadd, _hper, hcoord, _hW, _hn, _hWz, _hWa, _hWp, _hWc⟩ :=
    Input2LiteralDatumFields515.literal_datum_fields Dcs hDcs Grcs hGrcs Wcs hWcs
  have hfun : D.rho s = fun n => rhoc s n := by
    funext n
    exact Subtype.ext ((hrho s n).trans (hcoord s n).symm)
  rw [hfun]
  exact (rhoc s).continuous

/-- The literal coordinate triple of `D.rho s`, in the componentwise form used by
`Input2CoreCircleCommute472.core_circle_commute`. -/
theorem rho_coord
    (D : KWCircle.Datum (F := CValue) ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hrho : ∀ (s : ℝ) (n : Sphere3), ((D.rho s n : Sphere3) : Euc3) =
      (_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.cos s * (n : Euc3) 0 + Real.sin s * (n : Euc3) 1,
          -(Real.sin s * (n : Euc3) 0) + Real.cos s * (n : Euc3) 1, (n : Euc3) 2])
    (s : ℝ) (n : Sphere3) :
    (D.rho s n : Euc3) 0 = Real.cos s * (n : Euc3) 0 + Real.sin s * (n : Euc3) 1 ∧
    (D.rho s n : Euc3) 1 = -(Real.sin s * (n : Euc3) 0) + Real.cos s * (n : Euc3) 1 ∧
    (D.rho s n : Euc3) 2 = (n : Euc3) 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [hrho s n] <;> rfl

theorem circle_hb
    (C : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (hC : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
      x ∈ C ↔ ∃ f : Euc3 → CValue,
        (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) ∧
        ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
            ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
          hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x)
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
    (Dcs : ℝ → ℝ → Vec → Vec)
    (hDcs : ∀ (c s : ℝ) (v : Vec), Dcs c s v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Grcs : ℝ → ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGrcs : ∀ (c s : ℝ) (w : Fin 8 → Vec), Grcs c s w = ![Dcs c s (w 0),
      Dcs c s (c • w 1 - s • w 2), Dcs c s (s • w 1 + c • w 2), Dcs c s (w 3), Dcs c s (w 4),
      Dcs c s (c • w 5 - s • w 6), Dcs c s (s • w 5 + c • w 6), Dcs c s (w 7)])
    (Wcs : ℝ → ℝ → CValue → CValue)
    (hWcs : ∀ (c s : ℝ) (z : CValue), Wcs c s z = KWPairPrincipal314.complexify
      (Grcs c s (KWPairPrincipal314.reSlots z)) (Grcs c s (KWPairPrincipal314.imSlots z)))
    (D : KWCircle.Datum (F := CValue) ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hrho : ∀ (s : ℝ) (n : Sphere3), ((D.rho s n : Sphere3) : Euc3) =
      (_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.cos s * (n : Euc3) 0 + Real.sin s * (n : Euc3) 1,
          -(Real.sin s * (n : Euc3) 0) + Real.cos s * (n : Euc3) 1, (n : Euc3) 2])
    (hW : ∀ (s : ℝ) (z : CValue), D.W s z = Wcs (Real.cos s) (Real.sin s) z)
    (hp : ∀ (s : ℝ) (u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})), u ∈ C → D.U s u ∈ C) :
    ∀ (s : ℝ) (u : C), (B ⟨D.U s u, hp s u u.property⟩ :
      Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) = D.U s (B u) := by
  intro s u
  have hcs : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
  have hD : ∀ v : Vec, Dcs (Real.cos s) (Real.sin s) v = ![v 0,
      (Real.cos s ^ 2 - Real.sin s ^ 2) * v 1 - (2 * Real.sin s * Real.cos s) * v 2,
      (2 * Real.sin s * Real.cos s) * v 1 + (Real.cos s ^ 2 - Real.sin s ^ 2) * v 2] :=
    fun v => hDcs (Real.cos s) (Real.sin s) v
  have hGr : ∀ w : Fin 8 → Vec, Grcs (Real.cos s) (Real.sin s) w =
      ![Dcs (Real.cos s) (Real.sin s) (w 0),
        Dcs (Real.cos s) (Real.sin s) (Real.cos s • w 1 - Real.sin s • w 2),
        Dcs (Real.cos s) (Real.sin s) (Real.sin s • w 1 + Real.cos s • w 2),
        Dcs (Real.cos s) (Real.sin s) (w 3), Dcs (Real.cos s) (Real.sin s) (w 4),
        Dcs (Real.cos s) (Real.sin s) (Real.cos s • w 5 - Real.sin s • w 6),
        Dcs (Real.cos s) (Real.sin s) (Real.sin s • w 5 + Real.cos s • w 6),
        Dcs (Real.cos s) (Real.sin s) (w 7)] :=
    fun w => hGrcs (Real.cos s) (Real.sin s) w
  have hWc : ∀ z : CValue, D.W s z = KWPairPrincipal314.complexify
      (Grcs (Real.cos s) (Real.sin s) (KWPairPrincipal314.reSlots z))
      (Grcs (Real.cos s) (Real.sin s) (KWPairPrincipal314.imSlots z)) :=
    fun z => (hW s z).trans (hWcs (Real.cos s) (Real.sin s) z)
  have hprin := Input2CValueRotation407.cvalue_principal_rotation_covariance
    (Real.cos s) (Real.sin s) hcs (Dcs (Real.cos s) (Real.sin s)) hD
    (Grcs (Real.cos s) (Real.sin s)) hGr (D.W s) hWc
  have hpot := Input2CValuePotential410.cvalue_potential_rotation_covariance
    (Real.cos s) (Real.sin s) hcs (Dcs (Real.cos s) (Real.sin s)) hD
    (Grcs (Real.cos s) (Real.sin s)) hGr (D.W s) hWc
  exact Input2CoreCircleCommute472.core_circle_commute C B hBeval hC
    (Real.cos s) (Real.sin s) hcs (Dcs (Real.cos s) (Real.sin s)) hD
    (Grcs (Real.cos s) (Real.sin s)) hGr (D.W s) hWc hprin hpot
    (D.rho s) (rho_continuous Dcs hDcs Grcs hGrcs Wcs hWcs D hrho s) (rho_coord D hrho s)
    (D.mp s) (D.U s) (D.representative s) (hp s) u

end Input2CircleHbLiteral538
