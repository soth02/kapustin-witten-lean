import Input2ChargeOnePotentialClifford269

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra KWA3TransverseSymmetry
  Input2ChargeOnePotentialClifford269

namespace Input2CValueRotation407

set_option maxHeartbeats 800000 in
theorem principal_rotation_covariance (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (w : Fin 8 → Vec) :
    Gr (realRows 0 w) = c • realRows 0 (Gr w) + s • realRows 1 (Gr w) ∧
      Gr (realRows 1 w) = (-s) • realRows 0 (Gr w) + c • realRows 1 (Gr w) ∧
      Gr (realRows 2 w) = realRows 2 (Gr w) := by
  have hs : s ^ 2 = 1 - c ^ 2 := by linarith
  have hs3 : s ^ 3 = s * (1 - c ^ 2) := by rw [pow_succ, hs]; ring
  have hs4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by nlinarith [sq_nonneg (s ^ 2 - (1 - c ^ 2))]
  refine ⟨?_, ?_, ?_⟩ <;>
    funext r k <;> fin_cases r <;> fin_cases k <;>
    simp [hGr, realRows_zero, realRows_one, realRows_two, hD,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;>
    ring_nf <;> simp only [hs4, hs3, hs] <;> ring

open KWPairPrincipal314

 theorem principal_pack (j : Fin 3) (z : CValue) :
    principal j z = complexify (realRows j (reSlots z)) (realRows j (imSlots z)) := rfl

 theorem pack_mix (c s : ℝ) (a b a' b' : Fin 8 → Vec) :
    complexify (c • a + s • b) (c • a' + s • b') =
      (c : ℂ) • complexify a a' + (s : ℂ) • complexify b b' := by
  apply PiLp.ext
  intro rk
  simp only [complexify, Pi.add_apply, Pi.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem cvalue_principal_rotation_covariance (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (Wc : CValue → CValue)
    (hWc : ∀ z : CValue, Wc z = KWPairPrincipal314.complexify
      (Gr (KWPairPrincipal314.reSlots z)) (Gr (KWPairPrincipal314.imSlots z)))
    (z : CValue) :
    Wc (KWPairPrincipal314.principal 0 z) =
        (c : ℂ) • KWPairPrincipal314.principal 0 (Wc z) +
          (s : ℂ) • KWPairPrincipal314.principal 1 (Wc z) ∧
    Wc (KWPairPrincipal314.principal 1 z) =
        -(s : ℂ) • KWPairPrincipal314.principal 0 (Wc z) +
          (c : ℂ) • KWPairPrincipal314.principal 1 (Wc z) ∧
    Wc (KWPairPrincipal314.principal 2 z) = KWPairPrincipal314.principal 2 (Wc z) := by
  have hr := principal_rotation_covariance c s hcs D hD Gr hGr (reSlots z)
  have hi := principal_rotation_covariance c s hcs D hD Gr hGr (imSlots z)
  have hp (j : Fin 3) : Wc (principal j z) =
      complexify (Gr (realRows j (reSlots z))) (Gr (realRows j (imSlots z))) := by
    rw [hWc, principal_pack, reSlots_complexify, imSlots_complexify]
  have hq (j : Fin 3) : principal j (Wc z) =
      complexify (realRows j (Gr (reSlots z))) (realRows j (Gr (imSlots z))) := by
    rw [principal_pack, hWc, reSlots_complexify, imSlots_complexify]
  refine ⟨?_, ?_, ?_⟩
  · rw [hp, hq, hq, hr.1, hi.1, pack_mix]
  · rw [hp, hq, hq, hr.2.1, hi.2.1, pack_mix]
    simp only [Complex.ofReal_neg]
  · rw [hp, hq, hr.2.2, hi.2.2]


end Input2CValueRotation407
