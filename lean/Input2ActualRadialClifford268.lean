import LeibSmul359
set_option autoImplicit false
open KWSzaHtail258
open scoped BigOperators InnerProductSpace ComplexConjugate
noncomputable section
namespace Input2ActualRadialClifford268

private theorem integer_time_orth :
    KWPrincipalSymbol.symbolInt 0 * (KWPrincipalSymbol.symbolInt 0).transpose =
      (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide

theorem time_symbol_mul_transpose :
    KWPrincipalSymbol.symbol 0 * (KWPrincipalSymbol.symbol 0).transpose =
      (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  ext r c
  have hz := congrFun (congrFun integer_time_orth r) c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hz ⊢
  simp only [KWPrincipalSymbol.symbol, Matrix.map_apply]
  split_ifs at hz ⊢ <;> norm_cast at hz ⊢

theorem spatialSymbol_mul (j k : Fin 3) :
    KWA3TransverseSymmetry.spatialSymbol j * KWA3TransverseSymmetry.spatialSymbol k =
      -((KWPrincipalSymbol.symbol j.succ).transpose * KWPrincipalSymbol.symbol k.succ) := by
  have hj : KWA3TransverseSymmetry.spatialSymbol j =
      -((KWPrincipalSymbol.symbol j.succ).transpose * KWPrincipalSymbol.symbol 0) := by
    have h := congrArg Neg.neg (KWA3TransverseSymmetry.spatialSymbol_skew j)
    rw [neg_neg, KWA3TransverseSymmetry.spatialSymbol, Matrix.transpose_mul,
      Matrix.transpose_transpose] at h
    exact h.symm
  rw [hj, KWA3TransverseSymmetry.spatialSymbol, Matrix.neg_mul]
  congr 1
  calc
    ((KWPrincipalSymbol.symbol j.succ).transpose * KWPrincipalSymbol.symbol 0) *
        ((KWPrincipalSymbol.symbol 0).transpose * KWPrincipalSymbol.symbol k.succ)
      = (KWPrincipalSymbol.symbol j.succ).transpose *
          (KWPrincipalSymbol.symbol 0 * (KWPrincipalSymbol.symbol 0).transpose) *
          KWPrincipalSymbol.symbol k.succ := by
        simp only [Matrix.mul_assoc]
    _ = (KWPrincipalSymbol.symbol j.succ).transpose * KWPrincipalSymbol.symbol k.succ := by
        rw [time_symbol_mul_transpose, Matrix.mul_one]

theorem spatialSymbol_clifford (j k : Fin 3) (r c : Fin 8) :
    (KWA3TransverseSymmetry.spatialSymbol j * KWA3TransverseSymmetry.spatialSymbol k) r c +
      (KWA3TransverseSymmetry.spatialSymbol k * KWA3TransverseSymmetry.spatialSymbol j) r c =
        if j = k then (if r = c then (-2 : ℝ) else 0) else 0 := by
  have hm :
      KWA3TransverseSymmetry.spatialSymbol j * KWA3TransverseSymmetry.spatialSymbol k +
        KWA3TransverseSymmetry.spatialSymbol k * KWA3TransverseSymmetry.spatialSymbol j =
          -((KWPrincipalSymbol.symbol j.succ).transpose * KWPrincipalSymbol.symbol k.succ +
            (KWPrincipalSymbol.symbol k.succ).transpose * KWPrincipalSymbol.symbol j.succ) := by
    rw [spatialSymbol_mul j k, spatialSymbol_mul k j, neg_add]
  have hrc := congrFun (congrFun hm r) c
  rw [KWPrincipalSymbol.transpose_clifford j.succ k.succ] at hrc
  simp only [Fin.succ_inj, Matrix.add_apply, Matrix.neg_apply] at hrc
  rw [hrc]
  split_ifs with hjk heq
  · simp [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, heq]
  · simp [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, heq]
  · simp

theorem principal_comp_apply (j k : Fin 3) (v : CValue) (a : Fin 8 × Fin 3) :
    KWPairPrincipal314.principal j (KWPairPrincipal314.principal k v) a =
      ∑ t : Fin 8,
        (((KWA3TransverseSymmetry.spatialSymbol j *
          KWA3TransverseSymmetry.spatialSymbol k) a.1 t : ℝ) : ℂ) * v (t, a.2) := by
  simp only [KWPrincipalIBP345.principal_apply, Matrix.mul_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem principal_anticomm (j k : Fin 3) (v : CValue) :
    KWPairPrincipal314.principal j (KWPairPrincipal314.principal k v) +
      KWPairPrincipal314.principal k (KWPairPrincipal314.principal j v) =
        if j = k then (-2 : ℂ) • v else 0 := by
  apply PiLp.ext
  intro a
  rw [PiLp.add_apply, principal_comp_apply, principal_comp_apply, ← Finset.sum_add_distrib]
  split_ifs with hjk
  · have hsum :
        (∑ t : Fin 8,
          ((((KWA3TransverseSymmetry.spatialSymbol j *
              KWA3TransverseSymmetry.spatialSymbol k) a.1 t : ℝ) : ℂ) * v (t, a.2) +
           (((KWA3TransverseSymmetry.spatialSymbol k *
              KWA3TransverseSymmetry.spatialSymbol j) a.1 t : ℝ) : ℂ) * v (t, a.2))) =
        ∑ t : Fin 8, if a.1 = t then (-2 : ℂ) * v (t, a.2) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← add_mul, ← Complex.ofReal_add, spatialSymbol_clifford j k a.1 t, if_pos hjk]
      split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq, if_pos (Finset.mem_univ a.1)]
    simp [PiLp.smul_apply, smul_eq_mul]
  · have hsum :
        (∑ t : Fin 8,
          ((((KWA3TransverseSymmetry.spatialSymbol j *
              KWA3TransverseSymmetry.spatialSymbol k) a.1 t : ℝ) : ℂ) * v (t, a.2) +
           (((KWA3TransverseSymmetry.spatialSymbol k *
              KWA3TransverseSymmetry.spatialSymbol j) a.1 t : ℝ) : ℂ) * v (t, a.2))) =
        ∑ _t : Fin 8, (0 : ℂ) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← add_mul, ← Complex.ofReal_add, spatialSymbol_clifford j k a.1 t, if_neg hjk]
      simp
    rw [hsum, Finset.sum_const_zero]
    rfl

noncomputable def radialGamma (n : Fin 3 → ℝ) (z : CValue) : CValue :=
  ∑ j : Fin 3, (n j : ℂ) • KWPairPrincipal314.principal j z

theorem principal_sum (j : Fin 3) (s : Finset (Fin 3)) (f : Fin 3 → CValue) :
    KWPairPrincipal314.principal j (∑ k ∈ s, f k) =
      ∑ k ∈ s, KWPairPrincipal314.principal j (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [KWPrincipalIBP345.principal_zero]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, KWLeibSmul359.principal_add, ih, Finset.sum_insert hk]

theorem radialGamma_comp (n : Fin 3 → ℝ) (v : CValue) :
    radialGamma n (radialGamma n v) =
      ∑ j : Fin 3, ∑ k : Fin 3,
        ((n j : ℂ) * (n k : ℂ)) •
          KWPairPrincipal314.principal j (KWPairPrincipal314.principal k v) := by
  unfold radialGamma
  apply Finset.sum_congr rfl
  intro j _
  rw [principal_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [KWLeibSmul359.principal_smul, smul_smul]

theorem two_smul_radialGamma_sq (n : Fin 3 → ℝ) (v : CValue) :
    (2 : ℂ) • radialGamma n (radialGamma n v) =
      (2 : ℂ) • (-(((∑ j : Fin 3, (n j) ^ 2 : ℝ) : ℂ) • v)) := by
  have h1 := radialGamma_comp n v
  have h2 : radialGamma n (radialGamma n v) =
      ∑ j : Fin 3, ∑ k : Fin 3,
        ((n k : ℂ) * (n j : ℂ)) •
          KWPairPrincipal314.principal k (KWPairPrincipal314.principal j v) :=
    (radialGamma_comp n v).trans Finset.sum_comm
  have hadd : (2 : ℂ) • radialGamma n (radialGamma n v) =
      (∑ j : Fin 3, ∑ k : Fin 3,
        ((n j : ℂ) * (n k : ℂ)) •
          KWPairPrincipal314.principal j (KWPairPrincipal314.principal k v)) +
      (∑ j : Fin 3, ∑ k : Fin 3,
        ((n k : ℂ) * (n j : ℂ)) •
          KWPairPrincipal314.principal k (KWPairPrincipal314.principal j v)) := by
    rw [two_smul ℂ]
    exact congrArg₂ HAdd.hAdd h1 h2
  rw [hadd, ← Finset.sum_add_distrib]
  have hsum :
      (∑ j : Fin 3,
        ((∑ k : Fin 3, ((n j : ℂ) * (n k : ℂ)) •
            KWPairPrincipal314.principal j (KWPairPrincipal314.principal k v)) +
         (∑ k : Fin 3, ((n k : ℂ) * (n j : ℂ)) •
            KWPairPrincipal314.principal k (KWPairPrincipal314.principal j v)))) =
      ∑ j : Fin 3, (((n j) ^ 2 : ℝ) : ℂ) • ((-2 : ℂ) • v) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_add_distrib]
    have hinner :
        (∑ k : Fin 3,
          (((n j : ℂ) * (n k : ℂ)) •
              KWPairPrincipal314.principal j (KWPairPrincipal314.principal k v) +
           ((n k : ℂ) * (n j : ℂ)) •
              KWPairPrincipal314.principal k (KWPairPrincipal314.principal j v))) =
        ∑ k : Fin 3,
          if j = k then (((n j : ℂ) * (n k : ℂ)) • ((-2 : ℂ) • v)) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_comm (n k : ℂ) (n j : ℂ), ← smul_add, principal_anticomm j k v]
      split_ifs <;> simp
    rw [hinner, Finset.sum_ite_eq, if_pos (Finset.mem_univ j)]
    congr 1
    push_cast
    ring
  rw [hsum, ← Finset.sum_smul, Complex.ofReal_sum]
  apply PiLp.ext
  intro a
  simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

theorem radialGamma_sq (n : Fin 3 → ℝ) (v : CValue) :
    radialGamma n (radialGamma n v) =
      -(((∑ j : Fin 3, (n j) ^ 2 : ℝ) : ℂ) • v) := by
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h := congrArg (fun z : CValue => (2 : ℂ)⁻¹ • z) (two_smul_radialGamma_sq n v)
  simpa only [← mul_smul, inv_mul_cancel₀ h2ne, one_smul] using h

theorem radialGamma_skew (n : Fin 3 → ℝ) (v w : CValue) :
    ⟪radialGamma n v, w⟫_ℂ = -⟪v, radialGamma n w⟫_ℂ := by
  unfold radialGamma
  rw [sum_inner, inner_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    KWPairPrincipal314.principal_skew, mul_neg]

theorem radialGamma_inner_self (n : Fin 3 → ℝ) (v : CValue) :
    ⟪radialGamma n v, radialGamma n v⟫_ℂ =
      ((∑ j : Fin 3, (n j) ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ := by
  rw [radialGamma_skew, radialGamma_sq, inner_neg_right, neg_neg, inner_smul_right]

theorem radialGamma_norm_sq (n : Fin 3 → ℝ) (v : CValue) :
    ‖radialGamma n v‖ ^ 2 = (∑ j : Fin 3, (n j) ^ 2) * ‖v‖ ^ 2 := by
  have h : (((‖radialGamma n v‖ ^ 2 : ℝ) : ℂ) =
      (((∑ j : Fin 3, (n j) ^ 2) * ‖v‖ ^ 2 : ℝ) : ℂ)) := by
    calc
      ((‖radialGamma n v‖ ^ 2 : ℝ) : ℂ)
        = ⟪radialGamma n v, radialGamma n v⟫_ℂ := by
          simpa only [Complex.ofReal_pow] using
            (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (radialGamma n v)).symm
      _ = ((∑ j : Fin 3, (n j) ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ :=
          radialGamma_inner_self n v
      _ = (((∑ j : Fin 3, (n j) ^ 2) * ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]
          push_cast
          rfl
  exact Complex.ofReal_injective h

theorem actual_radial_clifford :
    (∀ (j k : Fin 3) (v : CValue),
      KWPairPrincipal314.principal j (KWPairPrincipal314.principal k v) +
        KWPairPrincipal314.principal k (KWPairPrincipal314.principal j v) =
          if j = k then (-2 : ℂ) • v else 0) ∧
    (∀ (n : Fin 3 → ℝ) (v w : CValue),
      let Γ : CValue → CValue := fun z =>
        ∑ j : Fin 3, (n j : ℂ) • KWPairPrincipal314.principal j z
      let q : ℝ := ∑ j : Fin 3, (n j) ^ 2
      Γ (Γ v) = -((q : ℂ) • v) ∧
        inner (𝕜 := ℂ) (Γ v) w = -inner (𝕜 := ℂ) v (Γ w) ∧
        ‖Γ v‖ ^ 2 = q * ‖v‖ ^ 2) :=
  ⟨principal_anticomm, fun n v w =>
    ⟨radialGamma_sq n v, radialGamma_skew n v w, radialGamma_norm_sq n v⟩⟩

end Input2ActualRadialClifford268
