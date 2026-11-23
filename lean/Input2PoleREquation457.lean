import Input2MeridianAb443
import Input2AngularFullActionLinearity336

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946

namespace Input2PoleREquation457

theorem principal_neg (j : Fin 3) (z : CValue) :
    KWPairPrincipal314.principal j (-z) = -KWPairPrincipal314.principal j z := by
  rw [← neg_one_smul ℂ z, KWLeibSmul359.principal_smul, neg_one_smul]

theorem principal_sub (j : Fin 3) (z w : CValue) :
    KWPairPrincipal314.principal j (z - w) =
      KWPairPrincipal314.principal j z - KWPairPrincipal314.principal j w := by
  rw [sub_eq_add_neg, KWLeibSmul359.principal_add, principal_neg, ← sub_eq_add_neg]

/-- `P_j (P_j v) = -v`, reproved from `principal_anticomm j j` as in Input2CValueGenerator407.lean:40-44. -/
theorem principal_sq (j : Fin 3) (v : CValue) :
    KWPairPrincipal314.principal j (KWPairPrincipal314.principal j v) = -v := by
  have h := Input2ActualRadialClifford268.principal_anticomm j j v
  rw [if_pos rfl] at h
  have h2 : (2 : ℂ) • KWPairPrincipal314.principal j (KWPairPrincipal314.principal j v) =
      (2 : ℂ) • (-v) := by
    rw [two_smul, h, smul_neg, neg_smul]
  exact smul_right_injective CValue (by norm_num : (2 : ℂ) ≠ 0) h2

/-- `T z := P0 (P2 z)` squares to `-1`. -/
theorem T_sq (z : CValue) :
    KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2
      (KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 z))) = -z := by
  have h := Input2ActualRadialClifford268.principal_anticomm 2 0 (KWPairPrincipal314.principal 2 z)
  simp only [show (2 : Fin 3) ≠ 0 by decide, if_false] at h
  have hh := eq_neg_of_add_eq_zero_left h
  rw [hh]
  simp only [principal_neg, principal_sq, neg_neg]

/-- Real scalar action on the complex fibre is the complex action of the cast. -/
theorem real_smul_eq (c : ℝ) (z : CValue) : c • z = ((c : ℝ) : ℂ) • z :=
  (Complex.coe_smul c z).symm


theorem pole_r_equation (gc : CValue → CValue) (κ : ℂ) (k : ℤ)
    (hκ : κ = ((k : ℝ) : ℂ) * Complex.I)
    (A B : ℝ → CValue →L[ℝ] CValue)
    (hAeq : ∀ b : ℝ, A b = (-(Real.sqrt (1 - b ^ 2))) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    (hBform : ∀ (b : ℝ) (φ : CValue), B b φ =
        -((((Real.sqrt (1 - b ^ 2))⁻¹ : ℝ) : ℂ) •
            (((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)) +
              ((b : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)))) -
          Input2ActualRadialClifford268.radialGamma
            (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
            (Input2ChargeOnePotentialClifford269.complexPot
              (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
              (b⁻¹ + b) (b⁻¹) (Real.sqrt (1 - b ^ 2)) 0 φ) - φ)
    (E h : CValue →L[ℝ] CValue)
    (hE : ∀ z : CValue, E z = Complex.I •
      KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 z))
    (hh : ∀ z : CValue, h z = -(Complex.I • gc z))
    (v v' : ℝ → CValue) (μ : ℂ)
    (hvd : ∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (v' b) b)
    (heq : ∀ b ∈ Set.Ioo (0 : ℝ) 1, A b (v' b) + B b (v b) = μ • v b)
    {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ∀ r ∈ Set.Ioc (0 : ℝ) d,
      HasDerivAt (fun s : ℝ => v (Real.sqrt (1 - s ^ 2)))
        ((1 / r) • E ((-(k : ℝ)) • v (Real.sqrt (1 - r ^ 2)) + h (v (Real.sqrt (1 - r ^ 2)))) +
          -((((Real.sqrt (1 - r ^ 2))⁻¹ : ℝ) : ℂ) •
            KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2
              (μ • v (Real.sqrt (1 - r ^ 2)) +
                KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1
                  (gc (v (Real.sqrt (1 - r ^ 2))) - κ • v (Real.sqrt (1 - r ^ 2)))) +
                Input2ActualRadialClifford268.radialGamma
                  (![r, 0, Real.sqrt (1 - r ^ 2)] : Fin 3 → ℝ)
                  (Input2ChargeOnePotentialClifford269.complexPot
                    (![r, 0, Real.sqrt (1 - r ^ 2)] : Fin 3 → ℝ)
                    ((Real.sqrt (1 - r ^ 2))⁻¹ + Real.sqrt (1 - r ^ 2))
                    ((Real.sqrt (1 - r ^ 2))⁻¹) r 0 (v (Real.sqrt (1 - r ^ 2)))) +
                v (Real.sqrt (1 - r ^ 2)))))) r := by
  intro r hr
  obtain ⟨hr0, hrd⟩ := hr
  have hr1 : r < 1 := lt_of_le_of_lt hrd hd1
  have hp : 0 < 1 - r ^ 2 := by nlinarith
  have hb0 : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hp
  have hbsq : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hp.le
  have hb1 : Real.sqrt (1 - r ^ 2) < 1 := by nlinarith
  have hsb : Real.sqrt (1 - Real.sqrt (1 - r ^ 2) ^ 2) = r := by
    rw [hbsq, sub_sub_cancel]; exact Real.sqrt_sq hr0.le
  have hbI : Real.sqrt (1 - r ^ 2) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hb0, hb1⟩
  -- (2) chain rule
  have hs : HasDerivAt (fun s : ℝ => Real.sqrt (1 - s ^ 2)) (-r / Real.sqrt (1 - r ^ 2)) r := by
    have h0 := (((hasDerivAt_id r).pow 2).const_sub 1).sqrt (ne_of_gt hp)
    convert h0 using 1
    simp only [id_eq]
    field_simp
    ring
  have hcomp : HasDerivAt (fun s : ℝ => v (Real.sqrt (1 - s ^ 2)))
      ((-r / Real.sqrt (1 - r ^ 2)) • v' (Real.sqrt (1 - r ^ 2))) r :=
    (hvd _ hbI).scomp r hs
  refine hcomp.congr_deriv ?_
  -- (1) the eigen-equation at b, with A and B substituted
  have he := heq _ hbI
  rw [hAeq, hsb] at he
  have hB := hBform (Real.sqrt (1 - r ^ 2)) (v (Real.sqrt (1 - r ^ 2)))
  rw [hsb] at hB
  generalize Real.sqrt (1 - r ^ 2) = b at he hB hb0 ⊢
  generalize v b = u at he hB ⊢
  generalize v' b = w at he ⊢
  change (-r) • KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 w) + B b u = μ • u
    at he
  rw [hB] at he
  have he2 := congrArg
    (fun z => KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 z)) he
  simp only at he2
  rw [hE, hh]
  subst hκ
  simp only [real_smul_eq, KWLeibSmul359.principal_add, principal_sub, principal_neg,
    KWLeibSmul359.principal_smul, T_sq, principal_sq, smul_add, smul_sub, smul_neg, smul_smul,
    Complex.I_mul_I] at he2 ⊢
  have hr0' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hb0' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
  linear_combination (norm := skip) (-((b : ℂ)⁻¹)) • he2
  match_scalars <;> (push_cast; field_simp; try ring)

end Input2PoleREquation457
