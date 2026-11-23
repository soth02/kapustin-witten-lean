import Input2CValueGenerator407

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra
open scoped InnerProductSpace

namespace Input2MeridianHB453


open KWPairPrincipal314 KWLeibSmul359

theorem principal_sub (j : Fin 3) (z w : CValue) :
    principal j (z - w) = principal j z - principal j w := by
  have hn : principal j (-w) = -principal j w := by
    simpa only [neg_one_smul] using principal_smul j (-1 : ℂ) w
  rw [sub_eq_add_neg, principal_add, hn, sub_eq_add_neg]

theorem swap (j k : Fin 3) (h : j ≠ k) (v : CValue) :
    principal j (principal k v) = -principal k (principal j v) := by
  have H := Input2ActualRadialClifford268.principal_anticomm j k v
  rw [if_neg h] at H
  exact eq_neg_of_add_eq_zero_left H

theorem pair_skew (j k : Fin 3) (h : j ≠ k) (z w : CValue) :
    ⟪principal j (principal k z), w⟫_ℂ = -⟪z, principal j (principal k w)⟫_ℂ := by
  rw [principal_skew, principal_skew, swap k j (Ne.symm h), inner_neg_right]
  abel

theorem first_order_defect (gc : CValue → CValue)
    (hcomm : ∀ z : CValue,
      gc (KWPairPrincipal314.principal 0 z) - KWPairPrincipal314.principal 0 (gc z) =
          KWPairPrincipal314.principal 1 z ∧
      gc (KWPairPrincipal314.principal 1 z) - KWPairPrincipal314.principal 1 (gc z) =
          -KWPairPrincipal314.principal 0 z ∧
      gc (KWPairPrincipal314.principal 2 z) = KWPairPrincipal314.principal 2 (gc z) ∧
      gc (KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 z)) =
          KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 (gc z)))
    (hgskew : ∀ z w : CValue, ⟪gc z, w⟫_ℂ = -⟪z, gc w⟫_ℂ)
    (κ : ℂ) (hκ : (starRingEnd ℂ) κ = -κ) (t : ℝ) (φ : CValue) :
    ⟪-(KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 (gc φ - κ • φ)) +
          ((t : ℝ) : ℂ) • KWPairPrincipal314.principal 2
            (KWPairPrincipal314.principal 1 (gc φ - κ • φ))), φ⟫_ℂ -
      ⟪φ, -(KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 (gc φ - κ • φ)) +
          ((t : ℝ) : ℂ) • KWPairPrincipal314.principal 2
            (KWPairPrincipal314.principal 1 (gc φ - κ • φ)))⟫_ℂ =
    -⟪φ, t • KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 φ)⟫_ℂ := by

  let X := fun z : CValue => gc z - κ • z
  have xs (z w : CValue) : ⟪X z, w⟫_ℂ = -⟪z, X w⟫_ℂ := by
    change ⟪gc z - κ • z, w⟫_ℂ = -⟪z, gc w - κ • w⟫_ℂ
    rw [inner_sub_left, inner_sub_right, hgskew, inner_smul_left, inner_smul_right, hκ]
    ring
  have xy (z : CValue) : X (principal 0 (principal 1 z)) =
      principal 0 (principal 1 (X z)) := by
    dsimp [X]
    simp only [principal_sub, principal_smul, (hcomm z).2.2.2]
  have xz (z : CValue) : X (principal 2 (principal 1 z)) =
      principal 2 (principal 1 (X z)) + principal 0 (principal 2 z) := by
    dsimp [X]
    have H := (hcomm z).2.1
    have H' : gc (principal 1 z) = principal 1 (gc z) - principal 0 z := by
      exact (sub_eq_iff_eq_add.mp H).trans (by abel)
    rw [(hcomm (principal 1 z)).2.2.1, H']
    simp only [principal_sub, principal_smul]
    rw [swap 2 0 (by decide)]
    abel
  have hy : ⟪principal 0 (principal 1 (X φ)), φ⟫_ℂ =
      ⟪φ, principal 0 (principal 1 (X φ))⟫_ℂ := by
    rw [pair_skew 0 1 (by decide), xs, neg_neg, xy]
  have hz : ⟪principal 2 (principal 1 (X φ)), φ⟫_ℂ =
      ⟪φ, principal 2 (principal 1 (X φ))⟫_ℂ + ⟪φ, principal 0 (principal 2 φ)⟫_ℂ := by
    rw [pair_skew 2 1 (by decide), xs, neg_neg, xz, inner_add_right]
  change ⟪-(principal 0 (principal 1 (X φ)) + (t : ℂ) • principal 2 (principal 1 (X φ))), φ⟫_ℂ -
    ⟪φ, -(principal 0 (principal 1 (X φ)) + (t : ℂ) • principal 2 (principal 1 (X φ)))⟫_ℂ = _
  simp only [inner_neg_left, inner_neg_right, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, hy, hz]
  simp only [← KWLeibSmul359.cast_smul, inner_smul_right]
  ring


theorem meridian_hb_literal
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (hgskew : ∀ z w : CValue, ⟪gc z, w⟫_ℂ = -⟪z, gc w⟫_ℂ)
    (hmodel : ∀ (n : Fin 3 → ℝ) (g2 h p q : ℝ) (z w : CValue),
      ⟪-Input2ActualRadialClifford268.radialGamma n
          (Input2ChargeOnePotentialClifford269.complexPot n g2 h p q z) - z, w⟫_ℂ =
        ⟪z, -Input2ActualRadialClifford268.radialGamma n
          (Input2ChargeOnePotentialClifford269.complexPot n g2 h p q w) - w⟫_ℂ)
    (κ : ℂ) (hκ : (starRingEnd ℂ) κ = -κ)
    (x : Euc3) (hx0 : 0 < x 0) (hx : x 0 ^ 2 + x 2 ^ 2 = 1) (φ : CValue) :
    ⟪-((((x 0)⁻¹ : ℝ) : ℂ) •
            (((x 0 : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)) +
              ((x 2 : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)))) -
          Input2ActualRadialClifford268.radialGamma (fun j => x j)
            (Input2ChargeOnePotentialClifford269.complexPot (fun j => x j)
              ((x 2)⁻¹ + x 2) ((x 2)⁻¹) (x 0) (x 1) φ) - φ, φ⟫_ℂ -
      ⟪φ, -((((x 0)⁻¹ : ℝ) : ℂ) •
            (((x 0 : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)) +
              ((x 2 : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)))) -
          Input2ActualRadialClifford268.radialGamma (fun j => x j)
            (Input2ChargeOnePotentialClifford269.complexPot (fun j => x j)
              ((x 2)⁻¹ + x 2) ((x 2)⁻¹) (x 0) (x 1) φ) - φ⟫_ℂ =
    -⟪φ, (x 2 / Real.sqrt (1 - x 2 ^ 2)) •
        KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 φ)⟫_ℂ := by

  have hr : Real.sqrt (1 - x 2 ^ 2) = x 0 := by
    have H : 1 - x 2 ^ 2 = x 0 ^ 2 := by linarith
    rw [H, Real.sqrt_sq hx0.le]
  have hn : x 0 ≠ 0 := ne_of_gt hx0
  have hs (U V : CValue) :
      (((x 0)⁻¹ : ℝ) : ℂ) • (((x 0 : ℝ) : ℂ) • U + ((x 2 : ℝ) : ℂ) • V) =
        U + ((x 2 / x 0 : ℝ) : ℂ) • V := by
    rw [smul_add, smul_smul, smul_smul]
    have hc : (((x 0)⁻¹ : ℝ) : ℂ) * ((x 0 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hn]
      rfl
    rw [hc, one_smul]
    congr 1
    push_cast
    congr 1
    ring
  simp only [hs]
  have H := first_order_defect gc
    (Input2CValueGenerator407.cvalue_generator_commutes D' hD' Ag hAg gc hgc)
    hgskew κ hκ (x 2 / x 0) φ
  have M := hmodel (fun j => x j) ((x 2)⁻¹ + x 2) ((x 2)⁻¹) (x 0) (x 1) φ φ
  rw [hr]
  simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right] at M ⊢
  simp only [inner_neg_left, inner_neg_right] at H
  linear_combination H + M


theorem meridian_hb_literal_minus
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (hgskew : ∀ z w : CValue, ⟪gc z, w⟫_ℂ = -⟪z, gc w⟫_ℂ)
    (hmodel : ∀ (n : Fin 3 → ℝ) (g2 h p q : ℝ) (z w : CValue),
      ⟪-Input2ActualRadialClifford268.radialGamma n
          (Input2ChargeOnePotentialClifford269.complexPot n g2 h p q z) - z, w⟫_ℂ =
        ⟪z, -Input2ActualRadialClifford268.radialGamma n
          (Input2ChargeOnePotentialClifford269.complexPot n g2 h p q w) - w⟫_ℂ)
    (k : ℕ) (x : Euc3) (hx0 : 0 < x 0) (hx : x 0 ^ 2 + x 2 ^ 2 = 1) (φ : CValue) :
    ⟪-((((x 0)⁻¹ : ℝ) : ℂ) •
            (((x 0 : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ - ((k : ℂ) * Complex.I) • φ)) +
              ((x 2 : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ - ((k : ℂ) * Complex.I) • φ)))) -
          Input2ActualRadialClifford268.radialGamma (fun j => x j)
            (Input2ChargeOnePotentialClifford269.complexPot (fun j => x j)
              ((x 2)⁻¹ + x 2) ((x 2)⁻¹) (x 0) (x 1) φ) - φ, φ⟫_ℂ -
      ⟪φ, -((((x 0)⁻¹ : ℝ) : ℂ) •
            (((x 0 : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ - ((k : ℂ) * Complex.I) • φ)) +
              ((x 2 : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ - ((k : ℂ) * Complex.I) • φ)))) -
          Input2ActualRadialClifford268.radialGamma (fun j => x j)
            (Input2ChargeOnePotentialClifford269.complexPot (fun j => x j)
              ((x 2)⁻¹ + x 2) ((x 2)⁻¹) (x 0) (x 1) φ) - φ⟫_ℂ =
    -⟪φ, (x 2 / Real.sqrt (1 - x 2 ^ 2)) •
        KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 φ)⟫_ℂ := by

  exact meridian_hb_literal D' hD' Ag hAg gc hgc hgskew hmodel
    ((k : ℂ) * Complex.I) (by simp) x hx0 hx φ


theorem meridian_hb_literal_plus
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (hgskew : ∀ z w : CValue, ⟪gc z, w⟫_ℂ = -⟪z, gc w⟫_ℂ)
    (hmodel : ∀ (n : Fin 3 → ℝ) (g2 h p q : ℝ) (z w : CValue),
      ⟪-Input2ActualRadialClifford268.radialGamma n
          (Input2ChargeOnePotentialClifford269.complexPot n g2 h p q z) - z, w⟫_ℂ =
        ⟪z, -Input2ActualRadialClifford268.radialGamma n
          (Input2ChargeOnePotentialClifford269.complexPot n g2 h p q w) - w⟫_ℂ)
    (k : ℕ) (x : Euc3) (hx0 : 0 < x 0) (hx : x 0 ^ 2 + x 2 ^ 2 = 1) (φ : CValue) :
    ⟪-((((x 0)⁻¹ : ℝ) : ℂ) •
            (((x 0 : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ + ((k : ℂ) * Complex.I) • φ)) +
              ((x 2 : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ + ((k : ℂ) * Complex.I) • φ)))) -
          Input2ActualRadialClifford268.radialGamma (fun j => x j)
            (Input2ChargeOnePotentialClifford269.complexPot (fun j => x j)
              ((x 2)⁻¹ + x 2) ((x 2)⁻¹) (x 0) (x 1) φ) - φ, φ⟫_ℂ -
      ⟪φ, -((((x 0)⁻¹ : ℝ) : ℂ) •
            (((x 0 : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ + ((k : ℂ) * Complex.I) • φ)) +
              ((x 2 : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ + ((k : ℂ) * Complex.I) • φ)))) -
          Input2ActualRadialClifford268.radialGamma (fun j => x j)
            (Input2ChargeOnePotentialClifford269.complexPot (fun j => x j)
              ((x 2)⁻¹ + x 2) ((x 2)⁻¹) (x 0) (x 1) φ) - φ⟫_ℂ =
    -⟪φ, (x 2 / Real.sqrt (1 - x 2 ^ 2)) •
        KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 φ)⟫_ℂ := by

  simpa only [neg_smul, sub_neg_eq_add] using
    meridian_hb_literal D' hD' Ag hAg gc hgc hgskew hmodel
      (-((k : ℂ) * Complex.I)) (by simp) x hx0 hx φ


end Input2MeridianHB453
