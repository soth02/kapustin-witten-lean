import Input2ChargeOnePotentialClifford269

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269

/-! Auxiliary lemmas for `Input2CValueGenerator407.cvalue_generator_commutes`
(card Commutes, job input2-gencomm-1432-5ca624). The namespace `Commutes1432Aux` is
module-unique. Every lemma is about the explicit operators of the frozen statement; no
commutation, Clifford relation or analytic premise is assumed. -/
namespace Commutes1432Aux

/-- Real slot form of the literal principal: `principal j` is `complexify` of `realRows j`
applied to the real and imaginary slots (definitional; `realRows` is the body of `principal`). -/
theorem principal_eq (j : Fin 3) (z : CValue) :
    KWPairPrincipal314.principal j z = KWPairPrincipal314.complexify
      (realRows j (KWPairPrincipal314.reSlots z)) (realRows j (KWPairPrincipal314.imSlots z)) :=
  rfl

theorem complexify_sub (a b c d : Fin 8 → Vec) :
    KWPairPrincipal314.complexify a b - KWPairPrincipal314.complexify c d =
      KWPairPrincipal314.complexify (a - c) (b - d) := by
  apply PiLp.ext
  intro rk
  simp only [KWPairPrincipal314.complexify, PiLp.sub_apply, Pi.sub_apply, Complex.ofReal_sub]
  ring

theorem complexify_neg (a b : Fin 8 → Vec) :
    -KWPairPrincipal314.complexify a b = KWPairPrincipal314.complexify (-a) (-b) := by
  apply PiLp.ext
  intro rk
  simp only [KWPairPrincipal314.complexify, PiLp.neg_apply, Pi.neg_apply, Complex.ofReal_neg]
  ring

theorem principal_neg (j : Fin 3) (z : CValue) :
    KWPairPrincipal314.principal j (-z) = -KWPairPrincipal314.principal j z := by
  rw [← neg_one_smul ℂ z, KWLeibSmul359.principal_smul, neg_one_smul]

/-- `P_j (P_j v) = -v`, from the accepted anticommutator `principal_anticomm j j`. -/
theorem principal_sq (j : Fin 3) (v : CValue) :
    KWPairPrincipal314.principal j (KWPairPrincipal314.principal j v) = -v := by
  have h := Input2ActualRadialClifford268.principal_anticomm j j v
  rw [if_pos rfl] at h
  have h2 : (2 : ℂ) • KWPairPrincipal314.principal j (KWPairPrincipal314.principal j v) =
      (2 : ℂ) • (-v) := by
    rw [two_smul, h, smul_neg, neg_smul]
  exact smul_right_injective CValue (by norm_num : (2 : ℂ) ≠ 0) h2

/-- Real identity (i): `Ag R0 - R0 Ag = R1`. -/
theorem real_comm_zero (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (w : Fin 8 → Vec) :
    Ag (realRows 0 w) - realRows 0 (Ag w) = realRows 1 w := by
  funext r k
  fin_cases r <;> fin_cases k <;>
    simp [hAg, hD', realRows_zero, realRows_one, Pi.sub_apply, Pi.add_apply,
      Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Real identity (ii): `Ag R1 - R1 Ag = -R0`. -/
theorem real_comm_one (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (w : Fin 8 → Vec) :
    Ag (realRows 1 w) - realRows 1 (Ag w) = -realRows 0 w := by
  funext r k
  fin_cases r <;> fin_cases k <;>
    simp [hAg, hD', realRows_zero, realRows_one, Pi.sub_apply, Pi.add_apply,
      Pi.neg_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Real identity (iii): `Ag R2 = R2 Ag`. -/
theorem real_comm_two (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (w : Fin 8 → Vec) :
    Ag (realRows 2 w) = realRows 2 (Ag w) := by
  funext r k
  fin_cases r <;> fin_cases k <;>
    simp [hAg, hD', realRows_two, Pi.sub_apply, Pi.add_apply] <;> ring

/-- `gc (P_j z)` in slot form. -/
theorem gc_principal (Ag : (Fin 8 → Vec) → (Fin 8 → Vec)) (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (j : Fin 3) (z : CValue) :
    gc (KWPairPrincipal314.principal j z) = KWPairPrincipal314.complexify
      (Ag (realRows j (KWPairPrincipal314.reSlots z)))
      (Ag (realRows j (KWPairPrincipal314.imSlots z))) := by
  rw [hgc, principal_eq, KWPairPrincipal314.reSlots_complexify,
    KWPairPrincipal314.imSlots_complexify]

/-- `P_j (gc z)` in slot form. -/
theorem principal_gc (Ag : (Fin 8 → Vec) → (Fin 8 → Vec)) (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (j : Fin 3) (z : CValue) :
    KWPairPrincipal314.principal j (gc z) = KWPairPrincipal314.complexify
      (realRows j (Ag (KWPairPrincipal314.reSlots z)))
      (realRows j (Ag (KWPairPrincipal314.imSlots z))) := by
  rw [hgc, principal_eq, KWPairPrincipal314.reSlots_complexify,
    KWPairPrincipal314.imSlots_complexify]

end Commutes1432Aux

namespace Input2CValueGenerator407

theorem cvalue_generator_commutes
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (z : CValue) :
    gc (KWPairPrincipal314.principal 0 z) - KWPairPrincipal314.principal 0 (gc z) =
        KWPairPrincipal314.principal 1 z ∧
    gc (KWPairPrincipal314.principal 1 z) - KWPairPrincipal314.principal 1 (gc z) =
        -KWPairPrincipal314.principal 0 z ∧
    gc (KWPairPrincipal314.principal 2 z) = KWPairPrincipal314.principal 2 (gc z) ∧
    gc (KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 z)) =
        KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 (gc z)) := by
  -- (i) for an arbitrary vector, reused in (iv)
  have hi : ∀ y : CValue,
      gc (KWPairPrincipal314.principal 0 y) - KWPairPrincipal314.principal 0 (gc y) =
        KWPairPrincipal314.principal 1 y := by
    intro y
    rw [Commutes1432Aux.gc_principal Ag gc hgc, Commutes1432Aux.principal_gc Ag gc hgc,
      Commutes1432Aux.complexify_sub, Commutes1432Aux.real_comm_zero D' hD' Ag hAg,
      Commutes1432Aux.real_comm_zero D' hD' Ag hAg]
    rfl
  have hii : gc (KWPairPrincipal314.principal 1 z) - KWPairPrincipal314.principal 1 (gc z) =
      -KWPairPrincipal314.principal 0 z := by
    rw [Commutes1432Aux.gc_principal Ag gc hgc, Commutes1432Aux.principal_gc Ag gc hgc,
      Commutes1432Aux.complexify_sub, Commutes1432Aux.real_comm_one D' hD' Ag hAg,
      Commutes1432Aux.real_comm_one D' hD' Ag hAg, Commutes1432Aux.principal_eq 0 z,
      Commutes1432Aux.complexify_neg]
  have hiii : gc (KWPairPrincipal314.principal 2 z) = KWPairPrincipal314.principal 2 (gc z) := by
    rw [Commutes1432Aux.gc_principal Ag gc hgc, Commutes1432Aux.principal_gc Ag gc hgc,
      Commutes1432Aux.real_comm_two D' hD' Ag hAg, Commutes1432Aux.real_comm_two D' hD' Ag hAg]
  refine ⟨hi z, hii, hiii, ?_⟩
  -- (iv): gc P0 P1 = (P0 gc + P1) P1 = P0 (P1 gc - P0) + P1 P1 = P0 P1 gc
  have e1 := sub_eq_iff_eq_add.mp (hi (KWPairPrincipal314.principal 1 z))
  have e2 := sub_eq_iff_eq_add.mp hii
  rw [e1, e2, KWLeibSmul359.principal_add, Commutes1432Aux.principal_neg,
    Commutes1432Aux.principal_sq, Commutes1432Aux.principal_sq]
  abel

end Input2CValueGenerator407
