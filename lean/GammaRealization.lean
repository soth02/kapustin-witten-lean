import AngularCoefficientMap

/-! # (parent-integrated copy: import switched to AngularCoefficientMap and the four duplicate linearity lemmas formAct_add/smul, gammaFiber_add/smul removed in favour of helper B's identical statements; see build/helper-comparisons.json) Packet 013, helper A: the actual `Γ(n) = Σ n_j K_j` fiber algebra and its `L²` realization

Fiber identities for the **literal** tables `K1 K2 K3` of the frozen interface (no assumed Clifford
relation): `‖Γ(n)x‖² = (Σ n_i²) ‖x‖²` and `Γ(n)² x = -(Σ n_i²) x`, both pure polynomial identities after slot
expansion; hence the isometry and Clifford square for unit `n`.  Linearity in `x`.  Then the actual
`Gamma : ValueL2 →ₗᵢ[ℝ] ValueL2` by pointwise action on the sphere (`|u| = 1` everywhere on the sphere, so no
`Splus` restriction is needed), with the representation lemma `Gamma_represents`. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularOperator

open MeasureTheory Set Finset Metric
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets KWStaticKWAlgebra
open KWAngularCarrier KWValueCarrier KWAngularClosedGraph KWAngularJointAdmission KWRegularityImports

/-! ## 1. Slot evaluation lemmas -/

@[simp] theorem formIdx_00 : formIdx (0, 0) = 0 := by decide
@[simp] theorem formIdx_01 : formIdx (0, 1) = 1 := by decide
@[simp] theorem formIdx_02 : formIdx (0, 2) = 2 := by decide
@[simp] theorem formIdx_03 : formIdx (0, 3) = 3 := by decide
@[simp] theorem formIdx_10 : formIdx (1, 0) = 4 := by decide
@[simp] theorem formIdx_11 : formIdx (1, 1) = 5 := by decide
@[simp] theorem formIdx_12 : formIdx (1, 2) = 6 := by decide
@[simp] theorem formIdx_13 : formIdx (1, 3) = 7 := by decide

theorem gammaFiber_apply (n : E3) (x : ValueVec) (s : Slot) :
    gammaFiber n x s = n 0 * formAct (K 0) x s + n 1 * formAct (K 1) x s + n 2 * formAct (K 2) x s := by
  simp only [gammaFiber, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem gammaFiber_eq_three (n : E3) (x : ValueVec) :
    gammaFiber n x = n 0 • formAct (K 0) x + n 1 • formAct (K 1) x + n 2 • formAct (K 2) x := by
  simp only [gammaFiber, Fin.sum_univ_three]

/-! ## 2. Linearity of the fiber actions -/

/-- The form action as a linear map. -/
noncomputable def formActLin (M : Fin 8 → Fin 8 → ℝ) : ValueVec →ₗ[ℝ] ValueVec where
  toFun := formAct M
  map_add' := formAct_add M
  map_smul' := formAct_smul M

/-- The form action as a continuous linear map (finite dimension). -/
noncomputable def formActL (M : Fin 8 → Fin 8 → ℝ) : ValueVec →L[ℝ] ValueVec :=
  LinearMap.toContinuousLinearMap (formActLin M)

theorem formActL_apply (M : Fin 8 → Fin 8 → ℝ) (x : ValueVec) : formActL M x = formAct M x := rfl

/-- `Γ(n)` as a linear map on the fiber. -/
noncomputable def gammaFiberL (n : E3) : ValueVec →ₗ[ℝ] ValueVec where
  toFun := gammaFiber n
  map_add' := gammaFiber_add n
  map_smul' := gammaFiber_smul n

/-! ## 3. The actual finite identities (pure polynomial identities of the literal tables) -/

set_option maxHeartbeats 4000000 in
/-- `‖Γ(n) x‖² = (Σ n_i²) ‖x‖²`, for the literal tables. -/
theorem gammaFiber_norm_sq_general (n : E3) (x : ValueVec) :
    ‖gammaFiber n x‖ ^ 2 = (∑ i : Fin 3, n i ^ 2) * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [Real.norm_eq_abs, sq_abs, gammaFiber_apply, formAct_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four, K, formIdx_00, formIdx_01, formIdx_02,
    formIdx_03, formIdx_10, formIdx_11, formIdx_12, formIdx_13, K1, K2, K3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four,
    Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons, zero_mul, one_mul, neg_mul, mul_zero, add_zero, zero_add,
    mul_neg, mul_one]
  ring

set_option maxHeartbeats 4000000 in
/-- `Γ(n)² x = -(Σ n_i²) x` slotwise, for the literal tables. -/
theorem gammaFiber_sq_apply (n : E3) (x : ValueVec) (s : Slot) :
    gammaFiber n (gammaFiber n x) s = -((∑ i : Fin 3, n i ^ 2) * x s) := by
  rcases s with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
  · simp only [gammaFiber_apply, formAct_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_three, Fin.sum_univ_four, K, formIdx_00, formIdx_01, formIdx_02, formIdx_03,
      formIdx_10, formIdx_11, formIdx_12, formIdx_13, K1, K2, K3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four,
      Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons, zero_mul, one_mul, neg_mul, mul_zero, add_zero,
      zero_add, mul_neg, mul_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    ring

/-- **Isometry of the actual `Γ(n)` for unit `n`.** -/
theorem gammaFiber_norm_sq (n : E3) (hn : ∑ i : Fin 3, n i ^ 2 = 1) (x : ValueVec) :
    ‖gammaFiber n x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [gammaFiber_norm_sq_general, hn, one_mul]

theorem gammaFiber_norm (n : E3) (hn : ∑ i : Fin 3, n i ^ 2 = 1) (x : ValueVec) :
    ‖gammaFiber n x‖ = ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (gammaFiber n x)), gammaFiber_norm_sq n hn x,
    Real.sqrt_sq (norm_nonneg x)]

/-- **Clifford square of the actual `Γ(n)` for unit `n`.** -/
theorem gammaFiber_gammaFiber (n : E3) (hn : ∑ i : Fin 3, n i ^ 2 = 1) (x : ValueVec) :
    gammaFiber n (gammaFiber n x) = -x := by
  ext s
  rw [gammaFiber_sq_apply, hn, one_mul, PiLp.neg_apply]

/-- On the unit sphere the hypothesis holds everywhere (accepted `sphere_sq_sum`). -/
theorem gammaFiber_norm_sphere (u : sphere (0 : E3) 1) (x : ValueVec) :
    ‖gammaFiber (u : E3) x‖ = ‖x‖ :=
  gammaFiber_norm _ (sphere_sq_sum u) x

theorem gammaFiber_gammaFiber_sphere (u : sphere (0 : E3) 1) (x : ValueVec) :
    gammaFiber (u : E3) (gammaFiber (u : E3) x) = -x :=
  gammaFiber_gammaFiber _ (sphere_sq_sum u) x

/-! ## 4. The `L²` realization on `σplus` -/

/-- The pointwise image of an `L²` class. -/
noncomputable def gammaFun (f : ValueL2) : sphere (0 : E3) 1 → ValueVec := fun u => gammaFiber (u : E3) (f u)

theorem gammaFun_aestronglyMeasurable (f : ValueL2) : AEStronglyMeasurable (gammaFun f) σplus := by
  have hf : AEStronglyMeasurable (fun u : sphere (0 : E3) 1 => f u) σplus := Lp.aestronglyMeasurable f
  have hK : ∀ j : Fin 3, AEStronglyMeasurable (fun u : sphere (0 : E3) 1 => formAct (K j) (f u)) σplus :=
    fun j => (formActL (K j)).continuous.comp_aestronglyMeasurable hf
  have hc : ∀ j : Fin 3, AEStronglyMeasurable (fun u : sphere (0 : E3) 1 => (u : E3) j) σplus :=
    fun j => ((measurable_pi_apply j).comp (measurable_subtype_coe :
      Measurable (fun u : sphere (0 : E3) 1 => (u : E3)))).aestronglyMeasurable
  have : gammaFun f = fun u : sphere (0 : E3) 1 => (u : E3) 0 • formAct (K 0) (f u)
      + (u : E3) 1 • formAct (K 1) (f u) + (u : E3) 2 • formAct (K 2) (f u) := by
    funext u; exact gammaFiber_eq_three _ _
  rw [this]
  exact (((hc 0).smul (hK 0)).add ((hc 1).smul (hK 1))).add ((hc 2).smul (hK 2))

theorem gammaFun_memLp (f : ValueL2) : MemLp (gammaFun f) 2 σplus :=
  MemLp.of_le (Lp.memLp f) (gammaFun_aestronglyMeasurable f)
    (Filter.Eventually.of_forall (fun u => (gammaFiber_norm_sphere u (f u)).le))

/-- The `L²` class of `u ↦ Γ(u)(f u)`. -/
noncomputable def gammaL2 (f : ValueL2) : ValueL2 := (gammaFun_memLp f).toLp (gammaFun f)

theorem gammaL2_represents (f : ValueL2) :
    (fun u => gammaL2 f u) =ᵐ[σplus] fun u => gammaFiber (u : E3) (f u) :=
  (gammaFun_memLp f).coeFn_toLp

theorem gammaL2_add (f g : ValueL2) : gammaL2 (f + g) = gammaL2 f + gammaL2 g := by
  apply Lp.ext
  have h1 : (fun u => gammaFiber (u : E3) ((f + g) u)) =ᵐ[σplus]
      fun u => gammaFiber (u : E3) (f u) + gammaFiber (u : E3) (g u) :=
    (Lp.coeFn_add f g).mono (fun u hu => by simp only [hu, Pi.add_apply, gammaFiber_add])
  have h2 : (fun u => (gammaL2 f + gammaL2 g) u) =ᵐ[σplus]
      fun u => gammaFiber (u : E3) (f u) + gammaFiber (u : E3) (g u) :=
    (Lp.coeFn_add _ _).trans ((gammaL2_represents f).add (gammaL2_represents g))
  exact (gammaL2_represents (f + g)).trans (h1.trans h2.symm)

theorem gammaL2_smul (c : ℝ) (f : ValueL2) : gammaL2 (c • f) = c • gammaL2 f := by
  apply Lp.ext
  have h1 : (fun u => gammaFiber (u : E3) ((c • f) u)) =ᵐ[σplus]
      fun u => c • gammaFiber (u : E3) (f u) :=
    (Lp.coeFn_smul c f).mono (fun u hu => by simp only [hu, Pi.smul_apply, gammaFiber_smul])
  have h2 : (fun u => (c • gammaL2 f) u) =ᵐ[σplus] fun u => c • gammaFiber (u : E3) (f u) :=
    (Lp.coeFn_smul c _).trans ((gammaL2_represents f).const_smul c)
  exact (gammaL2_represents (c • f)).trans (h1.trans h2.symm)

theorem gammaL2_norm_sq (f : ValueL2) : ‖gammaL2 f‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ((gammaL2_represents f).mono (fun u hu => ?_))
  simp only [hu, real_inner_self_eq_norm_sq, gammaFiber_norm_sphere]

theorem gammaL2_norm (f : ValueL2) : ‖gammaL2 f‖ = ‖f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (gammaL2 f)), gammaL2_norm_sq, Real.sqrt_sq (norm_nonneg f)]

/-- **The actual `Γ` as a real linear isometry of the value carrier.** -/
noncomputable def Gamma : ValueL2 →ₗᵢ[ℝ] ValueL2 where
  toFun := gammaL2
  map_add' := gammaL2_add
  map_smul' := gammaL2_smul
  norm_map' := gammaL2_norm

theorem Gamma_apply (f : ValueL2) : Gamma f = gammaL2 f := rfl

/-- **Representation**: `Γ f` is a.e. the pointwise `Γ(u)(f u)`. -/
theorem Gamma_represents (f : ValueL2) :
    (fun u => Gamma f u) =ᵐ[σplus] fun u => gammaFiber (u : E3) (f u) :=
  gammaL2_represents f

end KWAngularOperator

#print axioms KWAngularOperator.gammaFiber_norm_sq
#print axioms KWAngularOperator.gammaFiber_gammaFiber
#print axioms KWAngularOperator.Gamma
#print axioms KWAngularOperator.Gamma_represents
