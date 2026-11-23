import CAngularOperatorInterface

/-! # Packet 015 (helper A): the original static output rows and the orthogonal output normalization `p₀`

`origOutput v z : EuclideanSpace ℝ (Fin 8 × Fin 3)` is built **independently** from the eight rows (2) of
`outputs/full-kw-project/docs/OPERATOR_MATCH.md` §2 (order `q01 q02 q03 q12 q13 q23 g S`, Lie index `Fin 3`),
with `D_i = ∂_i + ad(A_i)`, `∂_0 = 0` (static), `∂_{j.succ} = derivAt v z j`, `A = spatialA z`, `P = spatialPhi z`,
`a i = valueAt v z (0, i, ·)`, `b i = valueAt v z (1, i, ·)`.  It is **not** defined through `physOperator`.

`p0Map` is the explicit signed permutation `p₀` of `scripts/verify_linear_energy.py` (`symbols()`):
`q01 → a1 (+), q02 → a2 (+), q03 → a3 (+), q12 → b3 (+), q13 → b2 (−), q23 → b1 (+), g → b0 (−), S → a0 (+)`.

* `norm_p0Map : ‖p0Map x‖ = ‖x‖` (signed permutation, Euclidean norm).
* `origOutput_eq_p0Map_physOperator : origOutput v z = p0Map (physOperator v z)` for **all** `v z`, checked
  slot by slot against the literal `K`/`N` tables (the `A_t = 0` entry of the seed is used: `physOperator` omits `ad(A_t)`).
* `p0Map_nonzero_witness`, `norm_origOutput_sq : ‖origOutput v z‖ ^ 2 = ‖physOperator v z‖ ^ 2`. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularOperator

open MeasureTheory Set Finset Metric Filter
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets KWStaticKWAlgebra
open KWAngularCarrier KWValueCarrier KWValueSmooth KWAngularSmooth
open KWAngularClosedGraph KWAngularJointAdmission KWRegularityImports KWCConeTransport

/-! ## 1. The original output carrier and the row ingredients -/

/-- Original static output: eight `su(2)`-valued rows `q01 q02 q03 q12 q13 q23 g S`. -/
abbrev OrigVec := EuclideanSpace ℝ (Fin 8 × Fin 3)

/-- `a_i(z)` : the connection perturbation component `i` at `z`. -/
noncomputable def aAt (v : SliceCorrection) (z : SpatialPoint) (i : Fin 4) : Fin 3 → ℝ :=
  fun k => valueAt v z (0, i, k)
/-- `b_i(z)` : the Higgs perturbation component `i` at `z`. -/
noncomputable def bAt (v : SliceCorrection) (z : SpatialPoint) (i : Fin 4) : Fin 3 → ℝ :=
  fun k => valueAt v z (1, i, k)

/-- `∂_i a_l` : `∂_0 = 0` (static), `∂_{j.succ} = derivAt v z j`. -/
noncomputable def partialA (v : SliceCorrection) (z : SpatialPoint) (l : Fin 4) : Fin 4 → Fin 3 → ℝ :=
  ![fun _ => 0, fun k => derivAt v z 0 (0, l, k), fun k => derivAt v z 1 (0, l, k),
    fun k => derivAt v z 2 (0, l, k)]
/-- `∂_i b_l`. -/
noncomputable def partialB (v : SliceCorrection) (z : SpatialPoint) (l : Fin 4) : Fin 4 → Fin 3 → ℝ :=
  ![fun _ => 0, fun k => derivAt v z 0 (1, l, k), fun k => derivAt v z 1 (1, l, k),
    fun k => derivAt v z 2 (1, l, k)]

theorem partialA_zero (v : SliceCorrection) (z : SpatialPoint) (l : Fin 4) :
    partialA v z l 0 = fun _ => 0 := rfl
theorem partialA_spatial (v : SliceCorrection) (z : SpatialPoint) (l : Fin 4) (j : Fin 3) :
    partialA v z l (spatialConnectionIndex j) = fun k => derivAt v z j (0, l, k) := by
  fin_cases j <;> rfl
theorem partialB_zero (v : SliceCorrection) (z : SpatialPoint) (l : Fin 4) :
    partialB v z l 0 = fun _ => 0 := rfl
theorem partialB_spatial (v : SliceCorrection) (z : SpatialPoint) (l : Fin 4) (j : Fin 3) :
    partialB v z l (spatialConnectionIndex j) = fun k => derivAt v z j (1, l, k) := by
  fin_cases j <;> rfl

/-- `D_i a_l = ∂_i a_l + [A_i, a_l]`. -/
noncomputable def covA (v : SliceCorrection) (z : SpatialPoint) (i l : Fin 4) : Fin 3 → ℝ :=
  partialA v z l i + bracket (spatialA z i) (aAt v z l)
/-- `D_i b_l = ∂_i b_l + [A_i, b_l]`. -/
noncomputable def covB (v : SliceCorrection) (z : SpatialPoint) (i l : Fin 4) : Fin 3 → ℝ :=
  partialB v z l i + bracket (spatialA z i) (bAt v z l)

/-- `C_ij = D_i a_j − D_j a_i − [b_i, P_j] − [P_i, b_j]`. -/
noncomputable def rowC (v : SliceCorrection) (z : SpatialPoint) (i j : Fin 4) : Fin 3 → ℝ :=
  covA v z i j - covA v z j i - bracket (bAt v z i) (spatialPhi z j) - bracket (spatialPhi z i) (bAt v z j)
/-- `B_ij = D_i b_j − D_j b_i + [a_i, P_j] − [a_j, P_i]`. -/
noncomputable def rowB (v : SliceCorrection) (z : SpatialPoint) (i j : Fin 4) : Fin 3 → ℝ :=
  covB v z i j - covB v z j i + bracket (aAt v z i) (spatialPhi z j) - bracket (aAt v z j) (spatialPhi z i)
/-- `g = −Σ_i (D_i b_i + [a_i, P_i])`. -/
noncomputable def rowG (v : SliceCorrection) (z : SpatialPoint) : Fin 3 → ℝ :=
  fun k => -∑ i : Fin 4, (covB v z i i k + bracket (aAt v z i) (spatialPhi z i) k)
/-- `S = Σ_i (D_i a_i + [P_i, b_i])`. -/
noncomputable def rowS (v : SliceCorrection) (z : SpatialPoint) : Fin 3 → ℝ :=
  fun k => ∑ i : Fin 4, (covA v z i i k + bracket (spatialPhi z i) (bAt v z i) k)

/-- The eight rows (2) of `OPERATOR_MATCH.md` §2 in the order `q01 q02 q03 q12 q13 q23 g S`. -/
noncomputable def origRows (v : SliceCorrection) (z : SpatialPoint) : Fin 8 → Fin 3 → ℝ :=
  ![rowC v z 0 1 + rowB v z 2 3, rowC v z 0 2 - rowB v z 1 3, rowC v z 0 3 + rowB v z 1 2,
    rowC v z 1 2 + rowB v z 0 3, rowC v z 1 3 - rowB v z 0 2, rowC v z 2 3 + rowB v z 0 1,
    rowG v z, rowS v z]

/-- **The original static output** at `z`, as a vector in `EuclideanSpace ℝ (Fin 8 × Fin 3)`. -/
noncomputable def origOutput (v : SliceCorrection) (z : SpatialPoint) : OrigVec :=
  (WithLp.equiv 2 _).symm (fun p : Fin 8 × Fin 3 => origRows v z p.1 p.2)

@[simp] theorem origOutput_apply (v : SliceCorrection) (z : SpatialPoint) (p : Fin 8 × Fin 3) :
    origOutput v z p = origRows v z p.1 p.2 := rfl

/-! ## 2. The signed permutation `p₀` -/

/-- Signs of the single nonzero entry of each row of `p₀`. -/
noncomputable def p0Sign : Fin 8 → ℝ := ![1, 1, 1, 1, -1, 1, -1, 1]
/-- Column (form slot) of the single nonzero entry of each row of `p₀`:
`q01 → a1, q02 → a2, q03 → a3, q12 → b3, q13 → b2, q23 → b1, g → b0, S → a0`. -/
noncomputable def p0Slot : Fin 8 → FormSlot :=
  ![(0, 1), (0, 2), (0, 3), (1, 3), (1, 2), (1, 1), (1, 0), (0, 0)]

/-- `(p₀ x)_{ρ,k} = sign ρ · x (slot ρ, k)`. -/
noncomputable def p0Map (x : ValueVec) : OrigVec :=
  (WithLp.equiv 2 _).symm (fun p : Fin 8 × Fin 3 => p0Sign p.1 * x ((p0Slot p.1).1, (p0Slot p.1).2, p.2))

@[simp] theorem p0Map_apply (x : ValueVec) (p : Fin 8 × Fin 3) :
    p0Map x p = p0Sign p.1 * x ((p0Slot p.1).1, (p0Slot p.1).2, p.2) := rfl

theorem p0Slot_0 : p0Slot 0 = (0, 1) := rfl
theorem p0Slot_1 : p0Slot 1 = (0, 2) := rfl
theorem p0Slot_2 : p0Slot 2 = (0, 3) := rfl
theorem p0Slot_3 : p0Slot 3 = (1, 3) := rfl
theorem p0Slot_4 : p0Slot 4 = (1, 2) := rfl
theorem p0Slot_5 : p0Slot 5 = (1, 1) := rfl
theorem p0Slot_6 : p0Slot 6 = (1, 0) := rfl
theorem p0Slot_7 : p0Slot 7 = (0, 0) := rfl
theorem p0Sign_0 : p0Sign 0 = 1 := rfl
theorem p0Sign_1 : p0Sign 1 = 1 := rfl
theorem p0Sign_2 : p0Sign 2 = 1 := rfl
theorem p0Sign_3 : p0Sign 3 = 1 := rfl
theorem p0Sign_4 : p0Sign 4 = -1 := rfl
theorem p0Sign_5 : p0Sign 5 = 1 := rfl
theorem p0Sign_6 : p0Sign 6 = -1 := rfl
theorem p0Sign_7 : p0Sign 7 = 1 := rfl

/-! ## 3. Bookkeeping lemmas -/

theorem slotSum_apply {ι : Type*} (t : Finset ι) (F : ι → ValueVec) (s : Slot) :
    (∑ j ∈ t, F j) s = ∑ j ∈ t, F j s := by
  classical
  refine Finset.induction_on t ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, PiLp.zero_apply]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

theorem formIdx_eq_00 : formIdx (0, 0) = 0 := by decide
theorem formIdx_eq_01 : formIdx (0, 1) = 1 := by decide
theorem formIdx_eq_02 : formIdx (0, 2) = 2 := by decide
theorem formIdx_eq_03 : formIdx (0, 3) = 3 := by decide
theorem formIdx_eq_10 : formIdx (1, 0) = 4 := by decide
theorem formIdx_eq_11 : formIdx (1, 1) = 5 := by decide
theorem formIdx_eq_12 : formIdx (1, 2) = 6 := by decide
theorem formIdx_eq_13 : formIdx (1, 3) = 7 := by decide

/-! ## 4. The four results -/

/-- `p₀` is an isometry of the Euclidean norm (signed permutation of the 24 slots). -/
theorem norm_p0Map (x : ValueVec) : ‖p0Map x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs, p0Map_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_eight, p0Slot_0, p0Slot_1, p0Slot_2,
    p0Slot_3, p0Slot_4, p0Slot_5, p0Slot_6, p0Slot_7, p0Sign_0, p0Sign_1, p0Sign_2, p0Sign_3,
    p0Sign_4, p0Sign_5, p0Sign_6, p0Sign_7]
  ring

set_option maxHeartbeats 4000000 in
/-- **The original rows are `p₀` applied to the normalized operator**, for every `v` and `z`. -/
theorem origOutput_eq_p0Map_physOperator (v : SliceCorrection) (z : SpatialPoint) :
    origOutput v z = p0Map (physOperator v z) := by
  ext p
  obtain ⟨ρ, k⟩ := p
  fin_cases ρ <;> fin_cases k <;>
  simp only [origOutput_apply, p0Map_apply, origRows, p0Sign, p0Slot, physOperator, PiLp.add_apply,
    slotSum_apply, formAct_apply, lieAct_apply, derivAt_apply, valueAt_apply, rowC, rowB, rowG, rowS,
    covA, covB, partialA, partialB, aAt, bAt, bracket, spatialA, spatialConnectionIndex,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_three, Fin.sum_univ_four, K, N, formIdx_eq_00, formIdx_eq_01, formIdx_eq_02,
    formIdx_eq_03, formIdx_eq_10, formIdx_eq_11, formIdx_eq_12, formIdx_eq_13, K1, K2, K3, N0, N1,
    N2, N3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ,
    Matrix.tail_cons, zero_mul, one_mul, neg_mul, mul_zero, add_zero, zero_add, mul_neg, mul_one,
    Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  ring

/-- `p₀` is not the zero map: the unit vector at slot `a1, T` is sent to a nonzero vector. -/
theorem p0Map_nonzero_witness : ∃ x : ValueVec, x ≠ 0 ∧ p0Map x ≠ 0 := by
  refine ⟨EuclideanSpace.single ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3)) 1, ?_, ?_⟩
  · intro h
    have := congrArg (fun y : ValueVec => y ((0 : Fin 2), (1 : Fin 4), (0 : Fin 3))) h
    simp at this
  · intro h
    have := congrArg (fun y : OrigVec => y ((0 : Fin 8), (0 : Fin 3))) h
    simp [p0Sign, p0Slot] at this

/-- Norm identity of the original output and the normalized operator. -/
theorem norm_origOutput_sq (v : SliceCorrection) (z : SpatialPoint) :
    ‖origOutput v z‖ ^ 2 = ‖physOperator v z‖ ^ 2 := by
  rw [origOutput_eq_p0Map_physOperator, norm_p0Map]

end KWAngularOperator

#print axioms KWAngularOperator.norm_p0Map
#print axioms KWAngularOperator.origOutput_eq_p0Map_physOperator
#print axioms KWAngularOperator.p0Map_nonzero_witness
#print axioms KWAngularOperator.norm_origOutput_sq
