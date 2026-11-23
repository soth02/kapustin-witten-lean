import Ylam369
import Tie368
/-! Job 388 (MW-CODOMAIN510-Lean), part 1: a pointwise sup-norm bound for the eight-row operator
`KWA1Operator.physicalLinear` (any background), specialised to the 321 `Pstd` at `standardReference`
(`A = 0`, `P = y⁻¹ • standardTriad`), and the comparison `rS y ≤ y` on `0 < y < 4`. -/
noncomputable section
open Set Filter
open scoped Classical Topology

namespace KWC388
open KWStaticKWAlgebra KWOperatorConjugation KWStaticKWReconstruction KWA1Operator KWTargetPerturbation

theorem bracket_norm (x y : Vec) : ‖bracket x y‖ ≤ 2 * ‖x‖ * ‖y‖ := by
  have hx : ∀ i, |x i| ≤ ‖x‖ := fun i => by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
  have hy : ∀ i, |y i| ≤ ‖y‖ := fun i => by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
  have key : ∀ i j k l : Fin 3, |x i * y j - x k * y l| ≤ 2 * ‖x‖ * ‖y‖ := by
    intro i j k l
    calc |x i * y j - x k * y l| ≤ |x i * y j| + |x k * y l| := abs_sub _ _
      _ = |x i| * |y j| + |x k| * |y l| := by rw [abs_mul, abs_mul]
      _ ≤ ‖x‖ * ‖y‖ + ‖x‖ * ‖y‖ :=
          add_le_add (mul_le_mul (hx i) (hy j) (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul (hx k) (hy l) (abs_nonneg _) (norm_nonneg _))
      _ = 2 * ‖x‖ * ‖y‖ := by ring
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact key 1 2 2 1
  · exact key 2 0 0 2
  · exact key 0 1 1 0

theorem br_le (x y : Fields) (i j : Fin 4) : ‖bracket (x i) (y j)‖ ≤ 2 * ‖x‖ * ‖y‖ :=
  (bracket_norm _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (by norm_num))
    (norm_le_pi_norm y j) (norm_nonneg _) (by positivity))

theorem jet_le (d : Jets) (i j : Fin 4) : ‖d i j‖ ≤ ‖d‖ :=
  (norm_le_pi_norm (d i) j).trans (norm_le_pi_norm d i)

theorem cov_le (A a : Fields) (da : Jets) (i j : Fin 4) :
    ‖cov A a da i j‖ ≤ ‖da‖ + 2 * ‖A‖ * ‖a‖ :=
  (norm_add_le _ _).trans (add_le_add (jet_le da i j) (br_le A a i j))

theorem hodge_le (B : Fin 4 → Fin 4 → Vec) (K : ℝ) (hK : 0 ≤ K) (hB : ∀ i j, ‖B i j‖ ≤ K)
    (i j : Fin 4) : ‖hodge B i j‖ ≤ K := by
  fin_cases i <;> fin_cases j <;> simp [hodge, hK, hB]

/-- The common row bound `4(‖da‖+‖db‖) + 8(‖A‖+‖P‖)(‖a‖+‖b‖)`. -/
noncomputable def rowBound (A P a b : Fields) (da db : Jets) : ℝ :=
  4 * (‖da‖ + ‖db‖) + 8 * (‖A‖ + ‖P‖) * (‖a‖ + ‖b‖)

theorem rowBound_nonneg (A P a b : Fields) (da db : Jets) : 0 ≤ rowBound A P a b da db := by
  unfold rowBound; positivity

theorem norm4s_le (w x y z : Vec) : ‖w - x - y - z‖ ≤ ‖w‖ + ‖x‖ + ‖y‖ + ‖z‖ :=
  (norm_sub_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans
    (add_le_add_right (norm_sub_le w x) _)) _)

theorem norm4m_le (w x y z : Vec) : ‖w - x + y - z‖ ≤ ‖w‖ + ‖x‖ + ‖y‖ + ‖z‖ :=
  (norm_sub_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans
    (add_le_add_right (norm_sub_le w x) _)) _)

theorem linearC_le (A P a b : Fields) (da : Jets) (i j : Fin 4) :
    ‖linearC A P a b da i j‖ ≤ 2 * (‖da‖ + 2 * ‖A‖ * ‖a‖) + 4 * ‖b‖ * ‖P‖ := by
  unfold linearC
  have h1 := cov_le A a da i j
  have h2 := cov_le A a da j i
  have h3 := br_le b P i j
  have h4 := br_le P b i j
  have e := norm4s_le (cov A a da i j) (cov A a da j i) (bracket (b i) (P j)) (bracket (P i) (b j))
  exact e.trans (by nlinarith)

theorem linearB_le (A P a b : Fields) (db : Jets) (i j : Fin 4) :
    ‖linearB A P a b db i j‖ ≤ 2 * (‖db‖ + 2 * ‖A‖ * ‖b‖) + 4 * ‖a‖ * ‖P‖ := by
  unfold linearB
  have h1 := cov_le A b db i j
  have h2 := cov_le A b db j i
  have h3 := br_le a P i j
  have h4 := br_le a P j i
  have e := norm4m_le (cov A b db i j) (cov A b db j i) (bracket (a i) (P j)) (bracket (a j) (P i))
  exact e.trans (by nlinarith)

theorem linearQ_le (A P a b : Fields) (da db : Jets) (i j : Fin 4) :
    ‖linearQ A P a b da db i j‖ ≤ rowBound A P a b da db := by
  unfold linearQ rowBound
  have hC := linearC_le A P a b da i j
  have hB := hodge_le (linearB A P a b db) (2 * (‖db‖ + 2 * ‖A‖ * ‖b‖) + 4 * ‖a‖ * ‖P‖)
    (by positivity) (linearB_le A P a b db) i j
  have := norm_add_le (linearC A P a b da i j) (hodge (linearB A P a b db) i j)
  have := norm_nonneg da; have := norm_nonneg db; have := norm_nonneg A; have := norm_nonneg P
  have := norm_nonneg a; have := norm_nonneg b
  nlinarith

theorem diag_le (A P a b : Fields) (d : Jets) (i : Fin 4) :
    ‖cov A b d i i + bracket (a i) (P i)‖ ≤ ‖d‖ + 2 * ‖A‖ * ‖b‖ + 2 * ‖a‖ * ‖P‖ :=
  (norm_add_le _ _).trans (by have := cov_le A b d i i; have := br_le a P i i; linarith)

theorem diag_le' (A P a b : Fields) (d : Jets) (i : Fin 4) :
    ‖cov A a d i i + bracket (P i) (b i)‖ ≤ ‖d‖ + 2 * ‖A‖ * ‖a‖ + 2 * ‖P‖ * ‖b‖ :=
  (norm_add_le _ _).trans (by have := cov_le A a d i i; have := br_le P b i i; linarith)

theorem norm4_le (w x y z : Vec) : ‖w + x + y + z‖ ≤ ‖w‖ + ‖x‖ + ‖y‖ + ‖z‖ :=
  (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans
    (add_le_add_right (norm_add_le w x) _)) _)

theorem linearG_le (A P a b : Fields) (da db : Jets) :
    ‖linearG A P a b db‖ ≤ rowBound A P a b da db := by
  unfold linearG rowBound
  rw [norm_neg]
  have h0 := diag_le A P a b db 0; have h1 := diag_le A P a b db 1
  have h2 := diag_le A P a b db 2; have h3 := diag_le A P a b db 3
  have e := norm4_le (cov A b db 0 0 + bracket (a 0) (P 0)) (cov A b db 1 1 + bracket (a 1) (P 1))
    (cov A b db 2 2 + bracket (a 2) (P 2)) (cov A b db 3 3 + bracket (a 3) (P 3))
  have := norm_nonneg da; have := norm_nonneg db; have := norm_nonneg A; have := norm_nonneg P
  have := norm_nonneg a; have := norm_nonneg b
  exact e.trans (by nlinarith)

theorem gaugeS_le (A P a b : Fields) (da db : Jets) :
    ‖gaugeS A P a b da‖ ≤ rowBound A P a b da db := by
  unfold gaugeS rowBound
  have h0 := diag_le' A P a b da 0; have h1 := diag_le' A P a b da 1
  have h2 := diag_le' A P a b da 2; have h3 := diag_le' A P a b da 3
  have e := norm4_le (cov A a da 0 0 + bracket (P 0) (b 0)) (cov A a da 1 1 + bracket (P 1) (b 1))
    (cov A a da 2 2 + bracket (P 2) (b 2)) (cov A a da 3 3 + bracket (P 3) (b 3))
  have := norm_nonneg da; have := norm_nonneg db; have := norm_nonneg A; have := norm_nonneg P
  have := norm_nonneg a; have := norm_nonneg b
  exact e.trans (by nlinarith)

/-- **Pointwise bound** for the eight-row operator, any background. -/
theorem physicalLinear_le (bg v : Correction) (p : Point) :
    ‖physicalLinear bg v p‖ ≤ rowBound (bg.1 p) (bg.2 p) (v.1 p) (v.2 p)
      (derivatives v.1 p) (derivatives v.2 p) := by
  refine (pi_norm_le_iff_of_nonneg (rowBound_nonneg _ _ _ _ _ _)).2 fun r => ?_
  fin_cases r
  · exact linearQ_le _ _ _ _ _ _ 0 1
  · exact linearQ_le _ _ _ _ _ _ 0 2
  · exact linearQ_le _ _ _ _ _ _ 0 3
  · exact linearQ_le _ _ _ _ _ _ 1 2
  · exact linearQ_le _ _ _ _ _ _ 1 3
  · exact linearQ_le _ _ _ _ _ _ 2 3
  · exact linearG_le _ _ _ _ _ _
  · exact gaugeS_le _ _ _ _ _ _

theorem triad_le : ‖KWA4NahmTau.standardTriad‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  fin_cases i <;> fin_cases k <;> simp [KWA4NahmTau.standardTriad]

theorem refP_le (p : Point) : ‖KWA4NahmPhysicalConnection.standardReference.2 p‖ ≤ |(p 3)⁻¹| := by
  have e : KWA4NahmPhysicalConnection.standardReference.2 p = (p 3)⁻¹ • KWA4NahmTau.standardTriad := by
    funext i; rfl
  rw [e, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) triad_le

theorem refA_eq (p : Point) : KWA4NahmPhysicalConnection.standardReference.1 p = 0 := rfl

/-- **Pstd bound** at the standard reference: `4(‖da‖+‖db‖) + 8 |y⁻¹| (‖a‖+‖b‖)`. -/
theorem Pstd_le (v : Correction) (p : Point) :
    ‖KWL0321.Pstd v p‖ ≤ 4 * (‖derivatives v.1 p‖ + ‖derivatives v.2 p‖) +
      8 * |(p 3)⁻¹| * (‖v.1 p‖ + ‖v.2 p‖) := by
  refine (physicalLinear_le _ v p).trans ?_
  unfold rowBound
  rw [refA_eq, norm_zero, zero_add]
  have := refP_le p
  have : 0 ≤ ‖v.1 p‖ + ‖v.2 p‖ := by positivity
  nlinarith

/-- `rS y ≤ y` on the open slab (the comparison that absorbs the Nahm pole `y⁻¹`). -/
theorem rS_le_self {y : ℝ} (h0 : 0 < y) : KWMW268.rS y ≤ y := by
  rcases le_total y 2 with h | h
  · exact (KWMW268.rS_lo h).le
  · have s0 := Real.smoothTransition.nonneg (y - 2)
    unfold KWMW268.rS
    nlinarith [mul_nonneg s0 (by linarith : (0:ℝ) ≤ y - 2)]

end KWC388
