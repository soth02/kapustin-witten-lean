import Input2ActualRadialClifford268
import Input2PolarTensorCore946
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946
open scoped BigOperators
namespace Input2ActualAngularPrincipal268

noncomputable def tangentialC (n : Fin 3 → ℝ) (j : Fin 3) (z : CValue) : CValue :=
  -(Input2ActualRadialClifford268.radialGamma n (KWPairPrincipal314.principal j z)) -
    (n j : ℂ) • z

theorem sphere3_sum_sq (omega : Sphere3) :
    (∑ j : Fin 3, ((omega : Euc3) j) ^ 2) = 1 := by
  have h : (omega : Euc3) ∈ Metric.sphere (0 : Euc3) 1 := omega.property
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one] at h
  change (∑ j : Fin 3, ((omega : Euc3) j) ^ 2) = 1 ^ 2 at h
  simpa only [one_pow] using h

theorem sphere3_sum_mul_smul (omega : Sphere3) (v : CValue) :
    (∑ j : Fin 3, ((omega : Euc3) j : ℂ) • (((omega : Euc3) j : ℂ) • v)) = v := by
  have hsq : ((∑ j : Fin 3, ((omega : Euc3) j) ^ 2 : ℝ) : ℂ) = 1 := by
    rw [sphere3_sum_sq omega, Complex.ofReal_one]
  have hsum :
      (∑ j : Fin 3, ((omega : Euc3) j : ℂ) • (((omega : Euc3) j : ℂ) • v)) =
        ((∑ j : Fin 3, ((omega : Euc3) j) ^ 2 : ℝ) : ℂ) • v := by
    rw [Complex.ofReal_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul, Complex.ofReal_pow, sq]
  rw [hsum, hsq, one_smul]

theorem radialGamma_sq_sphere (omega : Sphere3) (v : CValue) :
    Input2ActualRadialClifford268.radialGamma (omega : Euc3)
      (Input2ActualRadialClifford268.radialGamma (omega : Euc3) v) = -v := by
  rw [Input2ActualRadialClifford268.radialGamma_sq, sphere3_sum_sq omega,
    Complex.ofReal_one, one_smul]

theorem radialGamma_zero (n : Fin 3 → ℝ) :
    Input2ActualRadialClifford268.radialGamma n 0 = 0 := by
  unfold Input2ActualRadialClifford268.radialGamma
  simp [KWPrincipalIBP345.principal_zero]

theorem radialGamma_add (n : Fin 3 → ℝ) (z w : CValue) :
    Input2ActualRadialClifford268.radialGamma n (z + w) =
      Input2ActualRadialClifford268.radialGamma n z +
        Input2ActualRadialClifford268.radialGamma n w := by
  unfold Input2ActualRadialClifford268.radialGamma
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [KWLeibSmul359.principal_add, smul_add]

theorem radialGamma_smul (n : Fin 3 → ℝ) (c : ℂ) (z : CValue) :
    Input2ActualRadialClifford268.radialGamma n (c • z) =
      c • Input2ActualRadialClifford268.radialGamma n z := by
  unfold Input2ActualRadialClifford268.radialGamma
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [KWLeibSmul359.principal_smul, smul_comm]

theorem radialGamma_neg (n : Fin 3 → ℝ) (z : CValue) :
    Input2ActualRadialClifford268.radialGamma n (-z) =
      -(Input2ActualRadialClifford268.radialGamma n z) := by
  have h := radialGamma_smul n (-1 : ℂ) z
  simpa only [neg_one_smul] using h

theorem radialGamma_sub (n : Fin 3 → ℝ) (z w : CValue) :
    Input2ActualRadialClifford268.radialGamma n (z - w) =
      Input2ActualRadialClifford268.radialGamma n z -
        Input2ActualRadialClifford268.radialGamma n w := by
  rw [sub_eq_add_neg, radialGamma_add, radialGamma_neg, ← sub_eq_add_neg]

theorem radialGamma_sum (n : Fin 3 → ℝ) (s : Finset (Fin 3)) (f : Fin 3 → CValue) :
    Input2ActualRadialClifford268.radialGamma n (∑ k ∈ s, f k) =
      ∑ k ∈ s, Input2ActualRadialClifford268.radialGamma n (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [radialGamma_zero]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, radialGamma_add, ih, Finset.sum_insert hk]

theorem sum_smul_radialGamma_principal (n : Fin 3 → ℝ) (v : CValue) :
    (∑ j : Fin 3, (n j : ℂ) •
      Input2ActualRadialClifford268.radialGamma n (KWPairPrincipal314.principal j v)) =
    Input2ActualRadialClifford268.radialGamma n
      (Input2ActualRadialClifford268.radialGamma n v) := by
  change (∑ j : Fin 3, (n j : ℂ) •
      Input2ActualRadialClifford268.radialGamma n (KWPairPrincipal314.principal j v)) =
    Input2ActualRadialClifford268.radialGamma n
      (∑ j : Fin 3, (n j : ℂ) • KWPairPrincipal314.principal j v)
  rw [radialGamma_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [radialGamma_smul]

theorem tangentialC_add (n : Fin 3 → ℝ) (j : Fin 3) (z w : CValue) :
    tangentialC n j (z + w) = tangentialC n j z + tangentialC n j w := by
  unfold tangentialC
  rw [KWLeibSmul359.principal_add, radialGamma_add, smul_add]
  apply PiLp.ext
  intro a
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply]
  ring

theorem tangentialC_smul (n : Fin 3 → ℝ) (j : Fin 3) (c : ℂ) (z : CValue) :
    tangentialC n j (c • z) = c • tangentialC n j z := by
  unfold tangentialC
  rw [KWLeibSmul359.principal_smul, radialGamma_smul, smul_sub, smul_neg,
    smul_comm c (n j : ℂ) z]

theorem tangentialC_neg (n : Fin 3 → ℝ) (j : Fin 3) (z : CValue) :
    tangentialC n j (-z) = -(tangentialC n j z) := by
  have h := tangentialC_smul n j (-1 : ℂ) z
  simpa only [neg_one_smul] using h

theorem tangentialC_sub (n : Fin 3 → ℝ) (j : Fin 3) (z w : CValue) :
    tangentialC n j (z - w) = tangentialC n j z - tangentialC n j w := by
  rw [sub_eq_add_neg, tangentialC_add, tangentialC_neg, ← sub_eq_add_neg]

theorem tangential_sum_zero (omega : Sphere3) (v : CValue) :
    (∑ j : Fin 3, ((omega : Euc3) j : ℂ) •
      tangentialC (omega : Euc3) j v) = 0 := by
  unfold tangentialC
  have hdist :
      (∑ j : Fin 3, ((omega : Euc3) j : ℂ) •
        (-(Input2ActualRadialClifford268.radialGamma (omega : Euc3)
            (KWPairPrincipal314.principal j v)) -
          ((omega : Euc3) j : ℂ) • v)) =
      -(∑ j : Fin 3, ((omega : Euc3) j : ℂ) •
          Input2ActualRadialClifford268.radialGamma (omega : Euc3)
            (KWPairPrincipal314.principal j v)) -
        (∑ j : Fin 3, ((omega : Euc3) j : ℂ) • (((omega : Euc3) j : ℂ) • v)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_sub, smul_neg]
  rw [hdist, sum_smul_radialGamma_principal, radialGamma_sq_sphere,
    sphere3_sum_mul_smul, neg_neg, sub_self]

theorem principal_radialGamma_anticomm (n : Fin 3 → ℝ) (j : Fin 3) (v : CValue) :
    KWPairPrincipal314.principal j (Input2ActualRadialClifford268.radialGamma n v) +
      Input2ActualRadialClifford268.radialGamma n (KWPairPrincipal314.principal j v) =
        ((-2 : ℂ) * (n j : ℂ)) • v := by
  unfold Input2ActualRadialClifford268.radialGamma
  rw [Input2ActualRadialClifford268.principal_sum, ← Finset.sum_add_distrib]
  have hsum :
      (∑ k : Fin 3,
        (KWPairPrincipal314.principal j ((n k : ℂ) • KWPairPrincipal314.principal k v) +
         (n k : ℂ) • KWPairPrincipal314.principal k (KWPairPrincipal314.principal j v))) =
      ∑ k : Fin 3,
        if j = k then (n k : ℂ) • ((-2 : ℂ) • v) else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    rw [KWLeibSmul359.principal_smul, ← smul_add,
      Input2ActualRadialClifford268.principal_anticomm j k v]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq, if_pos (Finset.mem_univ j), smul_smul, mul_comm]

theorem radialGamma_principal_radialGamma (n : Fin 3 → ℝ) (j : Fin 3) (v : CValue) :
    Input2ActualRadialClifford268.radialGamma n
      (KWPairPrincipal314.principal j (Input2ActualRadialClifford268.radialGamma n v)) +
    Input2ActualRadialClifford268.radialGamma n
      (Input2ActualRadialClifford268.radialGamma n (KWPairPrincipal314.principal j v)) =
    ((-2 : ℂ) * (n j : ℂ)) • Input2ActualRadialClifford268.radialGamma n v := by
  rw [← radialGamma_add, principal_radialGamma_anticomm, radialGamma_smul]

theorem neg_radialGamma_tangentialC_sphere (omega : Sphere3) (j : Fin 3) (v : CValue) :
    -(Input2ActualRadialClifford268.radialGamma (omega : Euc3)
        (tangentialC (omega : Euc3) j v)) =
      -KWPairPrincipal314.principal j v +
        ((omega : Euc3) j : ℂ) • Input2ActualRadialClifford268.radialGamma (omega : Euc3) v := by
  unfold tangentialC
  rw [radialGamma_sub, radialGamma_neg, radialGamma_smul,
    radialGamma_sq_sphere omega (KWPairPrincipal314.principal j v)]
  apply PiLp.ext
  intro a
  simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem tangentialC_radialGamma_sphere (omega : Sphere3) (j : Fin 3) (v : CValue) :
    tangentialC (omega : Euc3) j
      (Input2ActualRadialClifford268.radialGamma (omega : Euc3) v) =
    -KWPairPrincipal314.principal j v +
      ((omega : Euc3) j : ℂ) • Input2ActualRadialClifford268.radialGamma (omega : Euc3) v := by
  unfold tangentialC
  have h1 := radialGamma_principal_radialGamma (omega : Euc3) j v
  rw [radialGamma_sq_sphere omega (KWPairPrincipal314.principal j v)] at h1
  apply PiLp.ext
  intro a
  have ha := congrArg (fun z : CValue => z a) h1
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at ha ⊢
  linear_combination -ha

theorem tangential_anticomm_radialGamma (omega : Sphere3) (j : Fin 3) (v : CValue) :
    tangentialC (omega : Euc3) j
      (Input2ActualRadialClifford268.radialGamma (omega : Euc3) v) =
    -(Input2ActualRadialClifford268.radialGamma (omega : Euc3)
      (tangentialC (omega : Euc3) j v)) := by
  rw [tangentialC_radialGamma_sphere, neg_radialGamma_tangentialC_sphere]

theorem principal_sq (j : Fin 3) (v : CValue) :
    KWPairPrincipal314.principal j (KWPairPrincipal314.principal j v) = -v := by
  have h := Input2ActualRadialClifford268.principal_anticomm j j v
  rw [if_pos rfl] at h
  apply PiLp.ext
  intro a
  have ha := congrArg (fun z : CValue => z a) h
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at ha ⊢
  linear_combination (1 / 2 : ℂ) * ha

theorem tangentialC_principal_self (n : Fin 3 → ℝ) (j : Fin 3) (v : CValue) :
    tangentialC n j (KWPairPrincipal314.principal j v) =
      Input2ActualRadialClifford268.radialGamma n v -
        (n j : ℂ) • KWPairPrincipal314.principal j v := by
  unfold tangentialC
  rw [principal_sq, radialGamma_neg, neg_neg]

theorem sum_tangentialC_principal_self (n : Fin 3 → ℝ) (v : CValue) :
    (∑ j : Fin 3, tangentialC n j (KWPairPrincipal314.principal j v)) =
      (2 : ℂ) • Input2ActualRadialClifford268.radialGamma n v := by
  have hsum :
      (∑ j : Fin 3, tangentialC n j (KWPairPrincipal314.principal j v)) =
        (∑ _j : Fin 3, Input2ActualRadialClifford268.radialGamma n v) -
          (∑ j : Fin 3, (n j : ℂ) • KWPairPrincipal314.principal j v) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact tangentialC_principal_self n j v
  rw [hsum, ← Input2ActualRadialClifford268.radialGamma, Fin.sum_univ_three]
  apply PiLp.ext
  intro a
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem tangential_two_gamma_contraction (omega : Sphere3) (v : CValue) :
    (∑ j : Fin 3,
      tangentialC (omega : Euc3) j
        (KWPairPrincipal314.principal j v -
          ((omega : Euc3) j : ℂ) • Input2ActualRadialClifford268.radialGamma (omega : Euc3) v)) =
      (2 : ℂ) • Input2ActualRadialClifford268.radialGamma (omega : Euc3) v := by
  have hsplit :
      (∑ j : Fin 3,
        tangentialC (omega : Euc3) j
          (KWPairPrincipal314.principal j v -
            ((omega : Euc3) j : ℂ) • Input2ActualRadialClifford268.radialGamma (omega : Euc3) v)) =
      (∑ j : Fin 3, tangentialC (omega : Euc3) j (KWPairPrincipal314.principal j v)) -
        (∑ j : Fin 3, ((omega : Euc3) j : ℂ) •
          tangentialC (omega : Euc3) j (Input2ActualRadialClifford268.radialGamma (omega : Euc3) v)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [tangentialC_sub, tangentialC_smul]
  rw [hsplit, sum_tangentialC_principal_self,
    tangential_sum_zero omega (Input2ActualRadialClifford268.radialGamma (omega : Euc3) v),
    sub_zero]

theorem actual_tangential_coefficients (omega : Sphere3) :
    let n : Euc3 := (omega : Euc3)
    let Γ : CValue → CValue := fun z =>
      ∑ j : Fin 3, (n j : ℂ) • KWPairPrincipal314.principal j z
    let C : Fin 3 → CValue → CValue := fun j z =>
      -(Γ (KWPairPrincipal314.principal j z)) - (n j : ℂ) • z
    (∀ v : CValue, ∑ j : Fin 3, (n j : ℂ) • C j v = 0) ∧
      (∀ (j : Fin 3) (v : CValue), C j (Γ v) = -(Γ (C j v))) ∧
      (∀ v : CValue,
        (∑ j : Fin 3, C j
          (KWPairPrincipal314.principal j v - (n j : ℂ) • Γ v)) =
            (2 : ℂ) • Γ v) :=
  ⟨tangential_sum_zero omega,
   tangential_anticomm_radialGamma omega,
   tangential_two_gamma_contraction omega⟩

end Input2ActualAngularPrincipal268
