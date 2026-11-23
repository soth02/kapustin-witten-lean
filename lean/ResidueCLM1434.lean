import Input2ChargeOnePotentialClifford269
import Mathlib.LinearAlgebra.Lagrange

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269

namespace Input2PoleResidueJoin408

/-! Helper lemmas (split from the single frozen theorem for declaration-local heartbeats;
the frozen statement below is unchanged). -/

theorem dprime_lin (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (a b : ℝ) (x y : Vec) : D' (a • x + b • y) = a • D' x + b • D' y := by
  rw [hD', hD', hD']
  funext k
  fin_cases k <;> simp <;> ring

theorem ag_lin (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (a b : ℝ) (u v : Fin 8 → Vec) : Ag (a • u + b • v) = a • Ag u + b • Ag v := by
  rw [hAg, hAg, hAg]
  funext r
  fin_cases r <;>
    simp only [Pi.add_apply, Pi.smul_apply, dprime_lin D' hD'] <;>
    simp <;> module

theorem reSlots_lin (c : ℂ) (x y : CValue) :
    KWPairPrincipal314.reSlots (c • x + y) =
      c.re • KWPairPrincipal314.reSlots x + (-c.im) • KWPairPrincipal314.imSlots x +
        KWPairPrincipal314.reSlots y := by
  funext r k
  simp [KWPairPrincipal314.reSlots, KWPairPrincipal314.imSlots, Complex.mul_re] <;> ring

theorem imSlots_lin (c : ℂ) (x y : CValue) :
    KWPairPrincipal314.imSlots (c • x + y) =
      c.im • KWPairPrincipal314.reSlots x + c.re • KWPairPrincipal314.imSlots x +
        KWPairPrincipal314.imSlots y := by
  funext r k
  simp [KWPairPrincipal314.reSlots, KWPairPrincipal314.imSlots, Complex.mul_im] <;> ring

theorem complexify_lin (c : ℂ) (a b a' b' : Fin 8 → Vec) :
    KWPairPrincipal314.complexify (c.re • a + (-c.im) • b + a') (c.im • a + c.re • b + b') =
      c • KWPairPrincipal314.complexify a b + KWPairPrincipal314.complexify a' b' := by
  apply PiLp.ext
  intro rk
  apply Complex.ext <;>
    simp [KWPairPrincipal314.complexify] <;> ring

/-- `gc` is complex-linear in the combined form `gc (c • x + y) = c • gc x + gc y`. -/
theorem gc_lin (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (c : ℂ) (x y : CValue) : gc (c • x + y) = c • gc x + gc y := by
  have ag3 : ∀ (p q : ℝ) (u v w : Fin 8 → Vec), Ag (p • u + q • v + w) =
      p • Ag u + q • Ag v + Ag w := by
    intro p q u v w
    have h1 := ag_lin D' hD' Ag hAg 1 1 (p • u + q • v) w
    have h2 := ag_lin D' hD' Ag hAg p q u v
    simp only [one_smul] at h1
    rw [h1, h2]
  rw [hgc, hgc, hgc, reSlots_lin, imSlots_lin, ag3, ag3, complexify_lin]

theorem principal_neg (j : Fin 3) (x : CValue) :
    KWPairPrincipal314.principal j (-x) = -KWPairPrincipal314.principal j x := by
  rw [← neg_one_smul ℂ x, KWLeibSmul359.principal_smul, neg_one_smul]

theorem principal_sq (j : Fin 3) (x : CValue) :
    KWPairPrincipal314.principal j (KWPairPrincipal314.principal j x) = -x := by
  have h2 := Input2ActualRadialClifford268.principal_anticomm j j x
  rw [if_pos rfl, ← two_smul ℂ] at h2
  have h3 : (2 : ℂ) • KWPairPrincipal314.principal j (KWPairPrincipal314.principal j x) =
      (2 : ℂ) • (-x) := by
    rw [h2, smul_neg, neg_smul]
  exact smul_right_injective CValue (two_ne_zero) h3

theorem principal_10 (x : CValue) :
    KWPairPrincipal314.principal 1 (KWPairPrincipal314.principal 0 x) =
      -KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 x) := by
  have h2 := Input2ActualRadialClifford268.principal_anticomm 1 0 x
  rw [if_neg (by decide)] at h2
  exact add_eq_zero_iff_eq_neg.mp h2

theorem principal_0101 (z : CValue) :
    KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1
      (KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 z))) = -z := by
  rw [principal_10, principal_neg, principal_sq, principal_sq, neg_neg]

/-- The seven-factor nodal polynomial of `W = {0, ±1, ±2, ±3}`. -/
theorem nodal_W :
    Lagrange.nodal ({0, 1, -1, 2, -2, 3, -3} : Finset ℝ) id =
      Polynomial.X ^ 7 - Polynomial.C 14 * Polynomial.X ^ 5 +
        Polynomial.C 49 * Polynomial.X ^ 3 - Polynomial.C 36 * Polynomial.X := by
  rw [Lagrange.nodal, Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
    Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
    Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
    Finset.prod_singleton]
  simp only [id, map_neg, map_zero, map_one, map_ofNat]
  ring

/-- Scalar bookkeeping: the evaluated nodal combination is `I` times the `hann` combination. -/
theorem nodal_scalar (A B C D : CValue)
    (hann : A + (14 : ℂ) • B + (49 : ℂ) • C + (36 : ℂ) • D = 0) :
    (-Complex.I) ^ 7 • A - (14 : ℝ) • ((-Complex.I) ^ 5 • B) +
      (49 : ℝ) • ((-Complex.I) ^ 3 • C) - (36 : ℝ) • -(Complex.I • D) = 0 := by
  have e7 : (-Complex.I) ^ 7 = Complex.I := by simp [pow_succ, Complex.ext_iff]
  have e5 : (-Complex.I) ^ 5 = -Complex.I := by simp [pow_succ, Complex.ext_iff]
  have e3 : (-Complex.I) ^ 3 = Complex.I := by simp [pow_succ, Complex.ext_iff]
  rw [e7, e5, e3, ← KWLeibSmul359.cast_smul, ← KWLeibSmul359.cast_smul,
    ← KWLeibSmul359.cast_smul]
  linear_combination (norm := module) Complex.I • hann

theorem pole_residue_clm_join
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (hcomm : ∀ z : CValue,
      gc (KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 z)) =
        KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 (gc z)))
    (hann : ∀ z : CValue,
      gc (gc (gc (gc (gc (gc (gc z)))))) + (14 : ℂ) • gc (gc (gc (gc (gc z)))) +
        (49 : ℂ) • gc (gc (gc z)) + (36 : ℂ) • gc z = 0) :
    ∃ E h : CValue →L[ℝ] CValue,
      (∀ z : CValue, E z = Complex.I •
        KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 z)) ∧
      (∀ z : CValue, h z = -(Complex.I • gc z)) ∧
      E * E = 1 ∧ E * h = h * E ∧
      Polynomial.aeval h (Lagrange.nodal ({0, 1, -1, 2, -2, 3, -3} : Finset ℝ) id) = 0 := by
  have gc_add : ∀ x y : CValue, gc (x + y) = gc x + gc y := by
    intro x y
    simpa only [one_smul] using gc_lin D' hD' Ag hAg gc hgc 1 x y
  have hz : gc 0 = 0 := by simpa using gc_lin D' hD' Ag hAg gc hgc (-1) 0 0
  have gc_smul : ∀ (c : ℂ) (x : CValue), gc (c • x) = c • gc x := by
    intro c x
    simpa only [add_zero, hz] using gc_lin D' hD' Ag hAg gc hgc c x 0
  obtain ⟨E, hE⟩ : ∃ E : CValue →L[ℝ] CValue, ∀ z : CValue, E z = Complex.I •
      KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 z) :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun z => Complex.I •
          KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 z)
        map_add' := by
          intro x y
          rw [KWLeibSmul359.principal_add, KWLeibSmul359.principal_add, smul_add]
        map_smul' := by
          intro r x
          rw [RingHom.id_apply, ← KWLeibSmul359.cast_smul r x,
            ← KWLeibSmul359.cast_smul r, KWLeibSmul359.principal_smul,
            KWLeibSmul359.principal_smul, smul_comm Complex.I (r : ℂ)] },
      fun z => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : CValue →L[ℝ] CValue, ∀ z : CValue, h z = -(Complex.I • gc z) :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun z => -(Complex.I • gc z)
        map_add' := by
          intro x y
          rw [gc_add, smul_add, neg_add]
        map_smul' := by
          intro r x
          rw [RingHom.id_apply, ← KWLeibSmul359.cast_smul r x,
            ← KWLeibSmul359.cast_smul r, gc_smul, smul_neg, smul_comm Complex.I (r : ℂ)] },
      fun z => rfl⟩
  have hpow : ∀ (n : ℕ) (z : CValue), (h ^ n) z = (-Complex.I) ^ n • gc^[n] z := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [pow_succ' h n, ContinuousLinearMap.mul_apply, ih, hh, gc_smul,
        Function.iterate_succ_apply', pow_succ' (-Complex.I) n, mul_smul, neg_smul]
  refine ⟨E, h, hE, hh, ?_, ?_, ?_⟩
  · -- E * E = 1
    refine ContinuousLinearMap.ext fun z => ?_
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, hE, hE,
      KWLeibSmul359.principal_smul, KWLeibSmul359.principal_smul, smul_smul,
      Complex.I_mul_I, principal_0101, neg_one_smul, neg_neg]
  · -- E * h = h * E from hcomm
    refine ContinuousLinearMap.ext fun z => ?_
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    simp only [hE, hh, principal_neg, KWLeibSmul359.principal_smul, gc_smul, hcomm, smul_neg]
  · -- nodal_W(h) = 0 from hann
    rw [nodal_W]
    refine ContinuousLinearMap.ext fun z => ?_
    simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.algebraMap_apply,
      ContinuousLinearMap.zero_apply]
    rw [hpow 7, hpow 5, hpow 3, hh]
    try simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    exact nodal_scalar _ _ _ _ (hann z)

end Input2PoleResidueJoin408
