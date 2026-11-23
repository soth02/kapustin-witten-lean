import Input2ZeroJetPotentialContinuity070
set_option autoImplicit false
open KWSzaHtail258 KWStaticKWAlgebra
namespace Input2OrdinaryPhaseAlgebra139

/-! Explicit colour phase algebra on the literal complex fibre. `rotV` is the real
rotation about the T axis that the skeleton's complex `R` applies in every row.
No analytic, scalar-background or generic-unitary premise is used. -/

/-- Real colour rotation; the real form of the skeleton's `R c s`. -/
noncomputable def rotV (c s : ℝ) (v : Vec) : Vec :=
  ![v 0, c * v 1 - s * v 2, s * v 1 + c * v 2]

/-- Colour rotation of each field slot. -/
noncomputable def rotF (c s : ℝ) (P : Fields) : Fields := fun i => rotV c s (P i)

/-- The skeleton's `R`, verbatim as a declaration. -/
noncomputable def Rc (c s : ℝ) (z : CValue) : CValue := fun rk =>
    if rk.2 = 0 then z rk
    else if rk.2 = 1 then
      (c : ℂ) * z (rk.1, 1) - (s : ℂ) * z (rk.1, 2)
    else (s : ℂ) * z (rk.1, 1) + (c : ℂ) * z (rk.1, 2)

/-- The skeleton's `C`, verbatim as a declaration. -/
noncomputable def Cm (A P : Fields) (z : CValue) : CValue :=
    KWPairPrincipal314.complexify
      (KWA3StaticTimeSplit.normalize (KWPrincipalSymbol.orderedRows A P
        (KWPairConsumer330.valA (KWPairPrincipal314.reSlots z))
        (KWPairConsumer330.valB (KWPairPrincipal314.reSlots z)) (0 : Jets) (0 : Jets)))
      (KWA3StaticTimeSplit.normalize (KWPrincipalSymbol.orderedRows A P
        (KWPairConsumer330.valA (KWPairPrincipal314.imSlots z))
        (KWPairConsumer330.valB (KWPairPrincipal314.imSlots z)) (0 : Jets) (0 : Jets)))

theorem vec3_ext {a b : Vec} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) :
    a = b := by
  funext k
  fin_cases k
  exacts [h0, h1, h2]

theorem cval_ext {z w : CValue} (h0 : ∀ r : Fin 8, z (r, 0) = w (r, 0))
    (h1 : ∀ r : Fin 8, z (r, 1) = w (r, 1)) (h2 : ∀ r : Fin 8, z (r, 2) = w (r, 2)) :
    z = w := by
  apply PiLp.ext
  rintro ⟨r, k⟩
  fin_cases k
  exacts [h0 r, h1 r, h2 r]

theorem Rc_0 (c s : ℝ) (z : CValue) (r : Fin 8) : Rc c s z (r, 0) = z (r, 0) := by
  rfl

theorem Rc_1 (c s : ℝ) (z : CValue) (r : Fin 8) :
    Rc c s z (r, 1) = (c : ℂ) * z (r, 1) - (s : ℂ) * z (r, 2) := by
  rfl

theorem Rc_2 (c s : ℝ) (z : CValue) (r : Fin 8) :
    Rc c s z (r, 2) = (s : ℂ) * z (r, 1) + (c : ℂ) * z (r, 2) := by
  rfl

theorem rotV_add (c s : ℝ) (a b : Vec) : rotV c s (a + b) = rotV c s a + rotV c s b := by
  refine vec3_ext ?_ ?_ ?_ <;> simp [rotV] <;> ring

theorem rotV_sub (c s : ℝ) (a b : Vec) : rotV c s (a - b) = rotV c s a - rotV c s b := by
  refine vec3_ext ?_ ?_ ?_ <;> simp [rotV] <;> ring

theorem rotV_neg (c s : ℝ) (a : Vec) : rotV c s (-a) = -rotV c s a := by
  refine vec3_ext ?_ ?_ ?_ <;> simp [rotV] <;> ring

theorem rotV_zero (c s : ℝ) : rotV c s 0 = 0 := by
  refine vec3_ext ?_ ?_ ?_ <;> simp [rotV]

theorem bracket_zero_left (v : Vec) : bracket 0 v = 0 := by
  refine vec3_ext ?_ ?_ ?_ <;> simp [bracket]

/-- Determinant-one rotation preserves the literal cross-product bracket. -/
theorem rotV_bracket (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (a b : Vec) :
    bracket (rotV c s a) (rotV c s b) = rotV c s (bracket a b) := by
  refine vec3_ext ?_ ?_ ?_
  · show (c * a 1 - s * a 2) * (s * b 1 + c * b 2) - (s * a 1 + c * a 2) * (c * b 1 - s * b 2)
      = a 1 * b 2 - a 2 * b 1
    linear_combination (a 1 * b 2 - a 2 * b 1) * hcs
  · show (s * a 1 + c * a 2) * b 0 - a 0 * (s * b 1 + c * b 2)
      = c * (a 2 * b 0 - a 0 * b 2) - s * (a 0 * b 1 - a 1 * b 0)
    ring
  · show a 0 * (c * b 1 - s * b 2) - (c * a 1 - s * a 2) * b 0
      = s * (a 2 * b 0 - a 0 * b 2) + c * (a 0 * b 1 - a 1 * b 0)
    ring

theorem cov_zero (a : Fields) (i j : Fin 4) :
    KWOperatorConjugation.cov 0 a 0 i j = 0 := by
  simp [KWOperatorConjugation.cov, bracket_zero_left]

theorem linearC_rot (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (P a b : Fields) (i j : Fin 4) :
    KWOperatorConjugation.linearC 0 (rotF c s P) (rotF c s a) (rotF c s b) 0 i j =
      rotV c s (KWOperatorConjugation.linearC 0 P a b 0 i j) := by
  simp only [KWOperatorConjugation.linearC, cov_zero, rotF, rotV_bracket c s hcs, rotV_sub,
    rotV_zero]

theorem linearB_rot (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (P a b : Fields) :
    KWOperatorConjugation.linearB 0 (rotF c s P) (rotF c s a) (rotF c s b) 0 =
      fun i j => rotV c s (KWOperatorConjugation.linearB 0 P a b 0 i j) := by
  funext i j
  simp only [KWOperatorConjugation.linearB, cov_zero, rotF, rotV_bracket c s hcs, rotV_sub,
    rotV_add, rotV_zero]

theorem hodge_rot (c s : ℝ) (B : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (fun i j => rotV c s (B i j)) i j = rotV c s (hodge B i j) := by
  fin_cases i <;> fin_cases j <;> simp [hodge, rotV_neg, rotV_zero]

theorem linearQ_rot (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (P a b : Fields) (i j : Fin 4) :
    KWOperatorConjugation.linearQ 0 (rotF c s P) (rotF c s a) (rotF c s b) 0 0 i j =
      rotV c s (KWOperatorConjugation.linearQ 0 P a b 0 0 i j) := by
  simp only [KWOperatorConjugation.linearQ, linearC_rot c s hcs, linearB_rot c s hcs, hodge_rot,
    rotV_add]

theorem linearG_rot (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (P a b : Fields) :
    KWOperatorConjugation.linearG 0 (rotF c s P) (rotF c s a) (rotF c s b) 0 =
      rotV c s (KWOperatorConjugation.linearG 0 P a b 0) := by
  simp only [KWOperatorConjugation.linearG, cov_zero, rotF, rotV_bracket c s hcs, rotV_add,
    rotV_neg, rotV_zero]

theorem gaugeS_rot (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (P a b : Fields) :
    KWOperatorConjugation.gaugeS 0 (rotF c s P) (rotF c s a) (rotF c s b) 0 =
      rotV c s (KWOperatorConjugation.gaugeS 0 P a b 0) := by
  simp only [KWOperatorConjugation.gaugeS, cov_zero, rotF, rotV_bracket c s hcs, rotV_add,
    rotV_zero]

/-- All eight literal rows (q01..q23, gauge g, gauge S) are colour covariant. -/
theorem orderedRows_rot (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (P a b : Fields) :
    KWPrincipalSymbol.orderedRows 0 (rotF c s P) (rotF c s a) (rotF c s b) 0 0 =
      fun r => rotV c s (KWPrincipalSymbol.orderedRows 0 P a b 0 0 r) := by
  funext r
  fin_cases r
  exacts [linearQ_rot c s hcs P a b 0 1, linearQ_rot c s hcs P a b 0 2,
    linearQ_rot c s hcs P a b 0 3, linearQ_rot c s hcs P a b 1 2,
    linearQ_rot c s hcs P a b 1 3, linearQ_rot c s hcs P a b 2 3,
    linearG_rot c s hcs P a b, gaugeS_rot c s hcs P a b]

/-- The signed time-symbol normalization acts on form rows only. -/
theorem normalize_rot (c s : ℝ) (x : Fin 8 → Vec) :
    KWA3StaticTimeSplit.normalize (fun r => rotV c s (x r)) =
      fun r => rotV c s (KWA3StaticTimeSplit.normalize x r) := by
  funext r
  fin_cases r
  exacts [rfl, rfl, rfl, rfl, (rotV_neg c s (x 6)).symm, rfl, (rotV_neg c s (x 4)).symm, rfl]

/-- Explicit rows of the rotated normal Higgs background: P0 = T, P1 = (0,c,s), P2 = (0,-s,c). -/
theorem pn_rows (c s : ℝ) :
    staticPhi 1 c s ![0, 0, 1] = (![![1, 0, 0], ![0, c, s], ![0, -s, c], 0] : Fields) := by
  funext i
  fin_cases i <;> refine vec3_ext ?_ ?_ ?_ <;> simp [staticPhi]

/-- First discriminator: PN(c,s) is the colour rotation of PN(1,0), slot by slot. -/
theorem phi_rot (c s : ℝ) :
    staticPhi 1 c s ![0, 0, 1] = rotF c s (staticPhi 1 1 0 ![0, 0, 1]) := by
  funext i
  fin_cases i <;> refine vec3_ext ?_ ?_ ?_ <;> simp [staticPhi, rotF, rotV]

/-- First discriminator on the actual row formula: PN(c,s) intertwining, all eight rows. -/
theorem pn_intertwining_rows (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (a b : Fields) :
    KWPrincipalSymbol.orderedRows 0 (staticPhi 1 c s ![0, 0, 1]) (rotF c s a) (rotF c s b) 0 0 =
      fun r => rotV c s
        (KWPrincipalSymbol.orderedRows 0 (staticPhi 1 1 0 ![0, 0, 1]) a b 0 0 r) := by
  rw [phi_rot c s]
  exact orderedRows_rot c s hcs _ a b

theorem valA_rot (c s : ℝ) (x : Fin 8 → Vec) :
    KWPairConsumer330.valA (fun r => rotV c s (x r)) = rotF c s (KWPairConsumer330.valA x) :=
  rfl

theorem valB_rot (c s : ℝ) (x : Fin 8 → Vec) :
    KWPairConsumer330.valB (fun r => rotV c s (x r)) = rotF c s (KWPairConsumer330.valB x) :=
  rfl

theorem reSlots_R (c s : ℝ) (z : CValue) :
    KWPairPrincipal314.reSlots (Rc c s z) = fun r => rotV c s (KWPairPrincipal314.reSlots z r) := by
  funext r
  refine vec3_ext ?_ ?_ ?_
  · show (Rc c s z (r, 0)).re = (z (r, 0)).re
    rw [Rc_0]
  · show (Rc c s z (r, 1)).re = c * (z (r, 1)).re - s * (z (r, 2)).re
    rw [Rc_1]
    simp [Complex.mul_re]
  · show (Rc c s z (r, 2)).re = s * (z (r, 1)).re + c * (z (r, 2)).re
    rw [Rc_2]
    simp [Complex.mul_re]

theorem imSlots_R (c s : ℝ) (z : CValue) :
    KWPairPrincipal314.imSlots (Rc c s z) = fun r => rotV c s (KWPairPrincipal314.imSlots z r) := by
  funext r
  refine vec3_ext ?_ ?_ ?_
  · show (Rc c s z (r, 0)).im = (z (r, 0)).im
    rw [Rc_0]
  · show (Rc c s z (r, 1)).im = c * (z (r, 1)).im - s * (z (r, 2)).im
    rw [Rc_1]
    simp [Complex.mul_im]
  · show (Rc c s z (r, 2)).im = s * (z (r, 1)).im + c * (z (r, 2)).im
    rw [Rc_2]
    simp [Complex.mul_im]

/-- Complexification of a row-wise real colour rotation is the complex colour action `R`. -/
theorem complexify_rot (c s : ℝ) (a b : Fin 8 → Vec) :
    KWPairPrincipal314.complexify (fun r => rotV c s (a r)) (fun r => rotV c s (b r)) =
      Rc c s (KWPairPrincipal314.complexify a b) := by
  refine cval_ext (fun r => ?_) (fun r => ?_) (fun r => ?_)
  · rw [Rc_0]
    rfl
  · rw [Rc_1]
    show ((c * a r 1 - s * a r 2 : ℝ) : ℂ) + Complex.I * ((c * b r 1 - s * b r 2 : ℝ) : ℂ) =
      (c : ℂ) * ((a r 1 : ℂ) + Complex.I * (b r 1 : ℂ)) -
        (s : ℂ) * ((a r 2 : ℂ) + Complex.I * (b r 2 : ℂ))
    push_cast
    ring
  · rw [Rc_2]
    show ((s * a r 1 + c * a r 2 : ℝ) : ℂ) + Complex.I * ((s * b r 1 + c * b r 2 : ℝ) : ℂ) =
      (s : ℂ) * ((a r 1 : ℂ) + Complex.I * (b r 1 : ℂ)) +
        (c : ℂ) * ((a r 2 : ℂ) + Complex.I * (b r 2 : ℂ))
    push_cast
    ring

/-- Real coefficient matrices mix rows only, so they commute with the colour rotation. -/
theorem matrixAction_rot (c s : ℝ) (M : KWA3TransverseSymmetry.CoefficientMatrix)
    (v : Fin 8 → Vec) :
    KWA3TransverseSymmetry.matrixAction M (fun r => rotV c s (v r)) =
      fun r => rotV c s (KWA3TransverseSymmetry.matrixAction M v r) := by
  funext r
  refine vec3_ext ?_ ?_ ?_
  · rfl
  · show ∑ x, M r x * (c * v x 1 - s * v x 2) = c * ∑ x, M r x * v x 1 - s * ∑ x, M r x * v x 2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · show ∑ x, M r x * (s * v x 1 + c * v x 2) = s * ∑ x, M r x * v x 1 + c * ∑ x, M r x * v x 2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem sq_norm_rot (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (a b : ℂ) :
    ‖(c : ℂ) * a - (s : ℂ) * b‖ ^ 2 + ‖(s : ℂ) * a + (c : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * hcs

/-- Conjunct (i): `R c s` preserves the Euclidean norm of the actual complex fibre. -/
theorem norm_R (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (z : CValue) : ‖Rc c s z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Fin.sum_univ_three, Rc_0, Rc_1, Rc_2]
  linarith [sq_norm_rot c s hcs (z (r, 1)) (z (r, 2))]

/-- Conjunct (ii), left inverse. -/
theorem R_inv_left (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (z : CValue) :
    Rc c (-s) (Rc c s z) = z := by
  have hC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  refine cval_ext (fun r => ?_) (fun r => ?_) (fun r => ?_)
  · simp only [Rc_0]
  · simp only [Rc_1, Rc_2]
    push_cast
    linear_combination z (r, 1) * hC
  · simp only [Rc_1, Rc_2]
    push_cast
    linear_combination z (r, 2) * hC

/-- Conjunct (ii), right inverse. -/
theorem R_inv_right (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (z : CValue) :
    Rc c s (Rc c (-s) z) = z := by
  have hC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  refine cval_ext (fun r => ?_) (fun r => ?_) (fun r => ?_)
  · simp only [Rc_0]
  · simp only [Rc_1, Rc_2]
    push_cast
    linear_combination z (r, 1) * hC
  · simp only [Rc_1, Rc_2]
    push_cast
    linear_combination z (r, 2) * hC

/-- Conjunct (iii), through the accepted principal328 `principal_real_symbol`. -/
theorem principal_R (c s : ℝ) (j : Fin 3) (z : CValue) :
    KWPairPrincipal314.principal j (Rc c s z) = Rc c s (KWPairPrincipal314.principal j z) := by
  rw [KWPairPrincipal314.principal_real_symbol, KWPairPrincipal314.principal_real_symbol,
    reSlots_R, imSlots_R, matrixAction_rot, matrixAction_rot]
  exact complexify_rot c s _ _

/-- Conjunct (iv): PN(c,s) intertwining on the normalized complexified zero-jet rows. -/
theorem C_rot (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (z : CValue) :
    Cm 0 (staticPhi 1 c s ![0, 0, 1]) (Rc c s z) =
      Rc c s (Cm 0 (staticPhi 1 1 0 ![0, 0, 1]) z) := by
  unfold Cm
  rw [phi_rot c s, reSlots_R, imSlots_R, valA_rot, valB_rot, valA_rot, valB_rot,
    orderedRows_rot c s hcs, orderedRows_rot c s hcs, normalize_rot, normalize_rot]
  exact complexify_rot c s _ _

theorem colour_phase_algebra (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
  let C : Fields → Fields → CValue → CValue := fun A P z =>
    KWPairPrincipal314.complexify
      (KWA3StaticTimeSplit.normalize (KWPrincipalSymbol.orderedRows A P
        (KWPairConsumer330.valA (KWPairPrincipal314.reSlots z))
        (KWPairConsumer330.valB (KWPairPrincipal314.reSlots z)) (0 : Jets) (0 : Jets)))
      (KWA3StaticTimeSplit.normalize (KWPrincipalSymbol.orderedRows A P
        (KWPairConsumer330.valA (KWPairPrincipal314.imSlots z))
        (KWPairConsumer330.valB (KWPairPrincipal314.imSlots z)) (0 : Jets) (0 : Jets)))
  let R : ℝ → ℝ → CValue → CValue := fun c s z rk =>
    if rk.2 = 0 then z rk
    else if rk.2 = 1 then
      (c : ℂ) * z (rk.1, 1) - (s : ℂ) * z (rk.1, 2)
    else (s : ℂ) * z (rk.1, 1) + (c : ℂ) * z (rk.1, 2)
  (∀ z : CValue, ‖R c s z‖ = ‖z‖) ∧
  (∀ z : CValue, R c (-s) (R c s z) = z ∧ R c s (R c (-s) z) = z) ∧
  (∀ (j : Fin 3) (z : CValue),
    KWPairPrincipal314.principal j (R c s z) =
      R c s (KWPairPrincipal314.principal j z)) ∧
  (∀ z : CValue,
    C 0 (staticPhi 1 c s ![0, 0, 1]) (R c s z) =
      R c s (C 0 (staticPhi 1 1 0 ![0, 0, 1]) z)) := by
  intro C R
  exact ⟨norm_R c s hcs, fun z => ⟨R_inv_left c s hcs z, R_inv_right c s hcs z⟩,
    fun j z => principal_R c s j z, fun z => C_rot c s hcs z⟩

/-- Unit vector at row 0, colour 1 (T6 witness). -/
noncomputable def e01 : CValue := fun rk => if rk = ((0 : Fin 8), (1 : Fin 3)) then 1 else 0

/-- T6: with `s` in place of `-s`, conjunct (ii) fails at c = 0, s = 1. -/
theorem wrong_phase_fails_inverse : ¬ ∀ z : CValue, Rc 0 1 (Rc 0 1 z) = z := by
  intro h
  have h1 := congrArg (fun w : CValue => w ((0 : Fin 8), (1 : Fin 3))) (h e01)
  simp only [Rc_1, Rc_2] at h1
  have e1 : e01 ((0 : Fin 8), (1 : Fin 3)) = 1 := by simp [e01]
  have e2 : e01 ((0 : Fin 8), (2 : Fin 3)) = 0 := by
    simp (config := { decide := true }) [e01]
  rw [e1, e2] at h1
  norm_num at h1

/-- Non-vacuity: c = 1, s = 0 satisfies the hypothesis and PN(1,0) is nonzero. -/
theorem unit_circle_witness : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 ∧ staticPhi 1 1 0 ![0, 0, 1] ≠ 0 := by
  refine ⟨by norm_num, fun h => ?_⟩
  have h0 := congrFun (congrFun h 0) 0
  simp [staticPhi] at h0

end Input2OrdinaryPhaseAlgebra139
