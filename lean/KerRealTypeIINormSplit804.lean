import KerRealJoinObjects796

set_option autoImplicit false
noncomputable section
namespace KerRealProjectionAlgebra800
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWCSliceJets KWTargetApproximation KWRegularityImports
open scoped ContDiff Topology RealInnerProductSpace

theorem inner_e (x : FieldValue) (t : Fin 2) (i : Fin 4) (k : Fin 3) :
    @inner ℝ FieldValue _ x (e t i k) = x (t,i,k) := by
  simp [PiLp.inner_apply, e, RCLike.inner_apply, mul_ite]

theorem invroot_sq : (Real.sqrt 2)⁻¹ ^ 2 = (1/2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

noncomputable def projLinear (s : Fin 5) : FieldValue →ₗ[ℝ] FieldValue where
  toFun := projValue s
  map_add' x y := by
    unfold projValue
    induction sectorBasis s with
    | nil => simp
    | cons v vs ih => simp_all [inner_add_left, add_smul]; abel
  map_smul' c x := by
    unfold projValue
    induction sectorBasis s with
    | nil => simp
    | cons v vs ih => simp_all [inner_smul_left, smul_add, smul_smul]

noncomputable def projCLM (s : Fin 5) : FieldValue →L[ℝ] FieldValue :=
  (projLinear s).toContinuousLinearMap

theorem projCLM_apply (s : Fin 5) (x : FieldValue) : projCLM s x = projValue s x := rfl

theorem openH : IsOpen spatialH := by
  exact isOpen_lt continuous_const (continuous_apply 2)

theorem line_differentiable (f : Field) (z : SpatialPoint) (j : Fin 3)
    (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun t => f (Function.update z j t)) (z j) := by
  have hu : DifferentiableAt ℝ (fun t : ℝ => Function.update z j t) (z j) := by
    apply differentiableAt_pi.mpr
    intro k
    by_cases h : k = j
    · subst k; simpa using (differentiableAt_id : DifferentiableAt ℝ (fun t : ℝ => t) (z j))
    · simpa [Function.update_of_ne h] using
        (differentiableAt_const (z k) : DifferentiableAt ℝ (fun _ : ℝ => z k) (z j))
  have hf' : DifferentiableAt ℝ f (Function.update z j (z j)) := by simpa using hf
  exact hf'.comp (z j) hu

noncomputable def firstJet (f : Field) (z : SpatialPoint) (j : Fin 3) : FieldValue :=
  deriv (fun t => f (Function.update z j t)) (z j)

theorem firstJet_component (f : Field) (z : SpatialPoint) (j : Fin 3)
    (hf : DifferentiableAt ℝ f z) (i : Slot) :
    spatialCoordDeriv (fun q => f q i) z j = firstJet f z j i := by
  exact ((EuclideanSpace.proj i : FieldValue →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    (z j) (line_differentiable f z j hf).hasDerivAt).deriv

theorem firstJet_proj (s : Fin 5) (f : Field) (z : SpatialPoint) (j : Fin 3)
    (hf : DifferentiableAt ℝ f z) :
    firstJet (proj s f) z j = projValue s (firstJet f z j) := by
  exact ((projCLM s).hasFDerivAt.comp_hasDerivAt
    (z j) (line_differentiable f z j hf).hasDerivAt).deriv

end KerRealProjectionAlgebra800

namespace KerRealTypeIINormSplit804
open KWSequential713 KWJoinObjects796 KWCSliceJets KWRegularityImports
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol
open KWA3StaticTimeSplit KWAlignedAugmentedSource
open KerRealProjectionAlgebra800
open scoped RealInnerProductSpace
theorem axis0 (v : Fin 3 → Fields) :
    Fin.cases (fun _ _ => (0 : ℝ)) v (0 : Fin 4) = (fun _ _ => (0 : ℝ)) := rfl
theorem axis1 (v : Fin 3 → Fields) :
    Fin.cases (fun _ _ => (0 : ℝ)) v (1 : Fin 4) = v 0 := rfl
theorem axis2 (v : Fin 3 → Fields) :
    Fin.cases (fun _ _ => (0 : ℝ)) v (2 : Fin 4) = v 1 := rfl
theorem axis3 (v : Fin 3 → Fields) :
    Fin.cases (fun _ _ => (0 : ℝ)) v (3 : Fin 4) = v 2 := rfl
/- Rational coordinate formula generated from the literal orthonormal bases. -/
noncomputable def rawP (s : Fin 5) (x : Slot → ℝ) (i : Slot) : ℝ :=
  ((match s.val with
  | 0 => ![![![x (0, 0, 0), x (0, 0, 1), x (0, 0, 2)], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![x (1, 3, 0), x (1, 3, 1), x (1, 3, 2)]]]
  | 1 => ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, x (1, 1, 1) / 2 + -x (1, 2, 2) / 2, x (1, 1, 2) / 2 + x (1, 2, 1) / 2], ![0, x (1, 1, 2) / 2 + x (1, 2, 1) / 2, -x (1, 1, 1) / 2 + x (1, 2, 2) / 2], ![0, 0, 0]]]
  | 2 => ![![![0, 0, 0], ![x (0, 1, 0), 0, 0], ![x (0, 2, 0), 0, 0], ![x (0, 3, 0), 0, 0]], ![![x (1, 0, 0), 0, 0], ![0, x (1, 1, 1) / 2 + x (1, 2, 2) / 2, x (1, 1, 2) / 2 + -x (1, 2, 1) / 2], ![0, -x (1, 1, 2) / 2 + x (1, 2, 1) / 2, x (1, 1, 1) / 2 + x (1, 2, 2) / 2], ![0, 0, 0]]]
  | 3 => ![![![0, 0, 0], ![0, x (0, 1, 1) / 2 + -x (0, 2, 2) / 2, x (0, 1, 2) / 2 + x (0, 2, 1) / 2], ![0, x (0, 1, 2) / 2 + x (0, 2, 1) / 2, -x (0, 1, 1) / 2 + x (0, 2, 2) / 2], ![0, x (0, 3, 1) / 2 + x (1, 0, 2) / 2, x (0, 3, 2) / 2 + -x (1, 0, 1) / 2]], ![![0, -x (0, 3, 2) / 2 + x (1, 0, 1) / 2, x (0, 3, 1) / 2 + x (1, 0, 2) / 2], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]
  | _ => ![![![0, 0, 0], ![0, x (0, 1, 1) / 2 + x (0, 2, 2) / 2, x (0, 1, 2) / 2 + -x (0, 2, 1) / 2], ![0, -x (0, 1, 2) / 2 + x (0, 2, 1) / 2, x (0, 1, 1) / 2 + x (0, 2, 2) / 2], ![0, x (0, 3, 1) / 2 + -x (1, 0, 2) / 2, x (0, 3, 2) / 2 + x (1, 0, 1) / 2]], ![![0, x (0, 3, 2) / 2 + x (1, 0, 1) / 2, -x (0, 3, 1) / 2 + x (1, 0, 2) / 2], ![x (1, 1, 0), 0, 0], ![x (1, 2, 0), 0, 0], ![0, 0, 0]]]
  ) : Fin 2 → Fin 4 → Fin 3 → ℝ) i.1 i.2.1 i.2.2

noncomputable def clearI (x : Slot → ℝ) (i : Slot) : ℝ :=
  if i.1 = 0 ∧ i.2.1 = 0 ∨ i.1 = 1 ∧ i.2.1 = 3 then 0 else x i

noncomputable def rawH (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) : Value :=
  normalize (orderedRows (staticA g) (staticPhi h p q g)
    (fun i k => x (0,i,k)) (fun i k => x (1,i,k))
    (fun axis => Fin.cases (fun _ _ => 0) (fun j i k => dx j (0,i,k)) axis)
    (fun axis => Fin.cases (fun _ _ => 0) (fun j i k => dx j (1,i,k)) axis))


set_option maxHeartbeats 800000 in
theorem rawH_row_0 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 0 0 = (dx 0 (0,1,0)) + (dx 1 (0,2,0)) + (dx 2 (0,3,0)) + (h) * (p) * (x (1,1,2)) + -(h) * (p) * (x (1,2,1)) + -(h) * (q) * (x (1,1,1)) + -(h) * (q) * (x (1,2,2)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_1 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 0 1 = (dx 0 (0,1,1)) + (dx 1 (0,2,1)) + (dx 2 (0,3,1)) + (g 0) * (x (0,2,2)) + -(g 1) * (x (0,1,2)) + -(g 2) * (x (1,0,2)) + (h) * (p) * (x (1,2,0)) + (h) * (q) * (x (1,1,0)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_2 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 0 2 = (dx 0 (0,1,2)) + (dx 1 (0,2,2)) + (dx 2 (0,3,2)) + (g 1) * (x (0,1,1)) + (g 2) * (x (1,0,1)) + -(g 0) * (x (0,2,1)) + (h) * (q) * (x (1,2,0)) + -(h) * (p) * (x (1,1,0)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_3 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 1 0 = (dx 1 (1,3,0)) + -(dx 0 (0,0,0)) + -(dx 2 (1,2,0)) + (h) * (p) * (x (1,0,2)) + -(h) * (p) * (x (0,3,1)) + -(h) * (q) * (x (0,3,2)) + -(h) * (q) * (x (1,0,1)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_4 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 1 1 = (dx 1 (1,3,1)) + -(dx 0 (0,0,1)) + -(dx 2 (1,2,1)) + (g 1) * (x (0,0,2)) + (g 0) * (x (1,3,2)) + (g 2) * (x (1,1,2)) + (h) * (p) * (x (0,3,0)) + (h) * (q) * (x (1,0,0)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_5 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 1 2 = (dx 1 (1,3,2)) + -(dx 0 (0,0,2)) + -(dx 2 (1,2,2)) + -(g 1) * (x (0,0,1)) + -(g 0) * (x (1,3,1)) + -(g 2) * (x (1,1,1)) + (h) * (q) * (x (0,3,0)) + -(h) * (p) * (x (1,0,0)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_6 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 2 0 = (dx 2 (1,1,0)) + -(dx 0 (1,3,0)) + -(dx 1 (0,0,0)) + (h) * (q) * (x (0,3,1)) + -(h) * (p) * (x (0,3,2)) + -(h) * (p) * (x (1,0,1)) + -(h) * (q) * (x (1,0,2)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_7 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 2 1 = (dx 2 (1,1,1)) + -(dx 0 (1,3,1)) + -(dx 1 (0,0,1)) + (g 1) * (x (1,3,2)) + (g 2) * (x (1,2,2)) + -(g 0) * (x (0,0,2)) + (h) * (p) * (x (1,0,0)) + -(h) * (q) * (x (0,3,0)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_8 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 2 2 = (dx 2 (1,1,2)) + -(dx 0 (1,3,2)) + -(dx 1 (0,0,2)) + (g 0) * (x (0,0,1)) + -(g 1) * (x (1,3,1)) + -(g 2) * (x (1,2,1)) + (h) * (p) * (x (0,3,0)) + (h) * (q) * (x (1,0,0)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_9 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 3 0 = (dx 0 (1,2,0)) + -(dx 1 (1,1,0)) + -(dx 2 (0,0,0)) + (h) * (p) * (x (0,1,1)) + (h) * (p) * (x (0,2,2)) + (h) * (q) * (x (0,1,2)) + -(h) * (q) * (x (0,2,1)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_10 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 3 1 = (dx 0 (1,2,1)) + -(dx 1 (1,1,1)) + -(dx 2 (0,0,1)) + (g 2) * (x (1,3,2)) + -(g 1) * (x (1,2,2)) + -(g 0) * (x (1,1,2)) + (h) * (q) * (x (0,2,0)) + -(h) * (p) * (x (0,1,0)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_11 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 3 2 = (dx 0 (1,2,2)) + -(dx 1 (1,1,2)) + -(dx 2 (0,0,2)) + (g 1) * (x (1,2,1)) + (g 0) * (x (1,1,1)) + -(g 2) * (x (1,3,1)) + -(h) * (p) * (x (0,2,0)) + -(h) * (q) * (x (0,1,0)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_12 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 4 0 = (dx 0 (1,1,0)) + (dx 1 (1,2,0)) + (dx 2 (1,3,0)) + (h) * (p) * (x (0,2,1)) + (h) * (q) * (x (0,1,1)) + (h) * (q) * (x (0,2,2)) + -(h) * (p) * (x (0,1,2)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_13 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 4 1 = (dx 0 (1,1,1)) + (dx 1 (1,2,1)) + (dx 2 (1,3,1)) + (g 0) * (x (1,2,2)) + (g 2) * (x (0,0,2)) + -(g 1) * (x (1,1,2)) + -(h) * (p) * (x (0,2,0)) + -(h) * (q) * (x (0,1,0)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_14 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 4 2 = (dx 0 (1,1,2)) + (dx 1 (1,2,2)) + (dx 2 (1,3,2)) + (g 1) * (x (1,1,1)) + -(g 0) * (x (1,2,1)) + -(g 2) * (x (0,0,1)) + (h) * (p) * (x (0,1,0)) + -(h) * (q) * (x (0,2,0)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_15 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 5 0 = (dx 1 (0,3,0)) + -(dx 0 (1,0,0)) + -(dx 2 (0,2,0)) + (h) * (p) * (x (1,3,1)) + (h) * (q) * (x (0,0,1)) + (h) * (q) * (x (1,3,2)) + -(h) * (p) * (x (0,0,2)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_16 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 5 1 = (dx 1 (0,3,1)) + -(dx 0 (1,0,1)) + -(dx 2 (0,2,1)) + (g 1) * (x (1,0,2)) + (g 0) * (x (0,3,2)) + -(g 2) * (x (0,1,2)) + -(h) * (p) * (x (1,3,0)) + -(h) * (q) * (x (0,0,0)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_17 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 5 2 = (dx 1 (0,3,2)) + -(dx 0 (1,0,2)) + -(dx 2 (0,2,2)) + (g 2) * (x (0,1,1)) + -(g 1) * (x (1,0,1)) + -(g 0) * (x (0,3,1)) + (h) * (p) * (x (0,0,0)) + -(h) * (q) * (x (1,3,0)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_18 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 6 0 = (dx 2 (0,1,0)) + -(dx 0 (0,3,0)) + -(dx 1 (1,0,0)) + (h) * (p) * (x (0,0,1)) + (h) * (p) * (x (1,3,2)) + (h) * (q) * (x (0,0,2)) + -(h) * (q) * (x (1,3,1)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_19 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 6 1 = (dx 2 (0,1,1)) + -(dx 0 (0,3,1)) + -(dx 1 (1,0,1)) + (g 1) * (x (0,3,2)) + -(g 0) * (x (1,0,2)) + -(g 2) * (x (0,2,2)) + (h) * (q) * (x (1,3,0)) + -(h) * (p) * (x (0,0,0)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_20 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 6 2 = (dx 2 (0,1,2)) + -(dx 0 (0,3,2)) + -(dx 1 (1,0,2)) + (g 0) * (x (1,0,1)) + (g 2) * (x (0,2,1)) + -(g 1) * (x (0,3,1)) + -(h) * (p) * (x (1,3,0)) + -(h) * (q) * (x (0,0,0)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_21 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 7 0 = (dx 0 (0,2,0)) + -(dx 1 (0,1,0)) + -(dx 2 (1,0,0)) + (h) * (q) * (x (1,2,1)) + -(h) * (p) * (x (1,1,1)) + -(h) * (p) * (x (1,2,2)) + -(h) * (q) * (x (1,1,2)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_22 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 7 1 = (dx 0 (0,2,1)) + -(dx 1 (0,1,1)) + -(dx 2 (1,0,1)) + -(g 1) * (x (0,2,2)) + -(g 0) * (x (0,1,2)) + -(g 2) * (x (0,3,2)) + (h) * (p) * (x (1,1,0)) + -(h) * (q) * (x (1,2,0)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem rawH_row_23 (g : Vec) (h p q : ℝ) (x : Slot → ℝ)
    (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q x dx 7 2 = (dx 0 (0,2,2)) + -(dx 1 (0,1,2)) + -(dx 2 (1,0,2)) + (g 1) * (x (0,2,1)) + (g 0) * (x (0,1,1)) + (g 2) * (x (0,3,1)) + (h) * (p) * (x (1,2,0)) + (h) * (q) * (x (1,1,0)) := by
  simp [rawH, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, staticA, staticPhi, Matrix.vecHead, Matrix.vecTail, axis0, axis1, axis2, axis3]
  <;> ring

set_option maxHeartbeats 800000 in
theorem projValue_rawP_0 (x : FieldValue) (i : Slot) :
    projValue 0 x i = rawP 0 (fun j => x j) i := by
  rcases i with ⟨t,i,k⟩
  fin_cases t <;> fin_cases i <;> fin_cases k <;>
    simp only [projValue, sectorBasis, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, rt, a, b,
      inner_add_right, inner_smul_right, inner_neg_right,
      KerRealProjectionAlgebra800.inner_e] <;>
    simp [e, rawP, Prod.ext_iff] <;>
    ring_nf <;> (try simp only [KerRealProjectionAlgebra800.invroot_sq]) <;> norm_num [Prod.ext_iff] <;> ring

set_option maxHeartbeats 800000 in
theorem projValue_rawP_1 (x : FieldValue) (i : Slot) :
    projValue 1 x i = rawP 1 (fun j => x j) i := by
  rcases i with ⟨t,i,k⟩
  fin_cases t <;> fin_cases i <;> fin_cases k <;>
    simp only [projValue, sectorBasis, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, rt, a, b,
      inner_add_right, inner_smul_right, inner_neg_right,
      KerRealProjectionAlgebra800.inner_e] <;>
    simp [e, rawP, Prod.ext_iff] <;>
    ring_nf <;> (try simp only [KerRealProjectionAlgebra800.invroot_sq]) <;> norm_num [Prod.ext_iff] <;> ring

set_option maxHeartbeats 800000 in
theorem projValue_rawP_2 (x : FieldValue) (i : Slot) :
    projValue 2 x i = rawP 2 (fun j => x j) i := by
  rcases i with ⟨t,i,k⟩
  fin_cases t <;> fin_cases i <;> fin_cases k <;>
    simp only [projValue, sectorBasis, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, rt, a, b,
      inner_add_right, inner_smul_right, inner_neg_right,
      KerRealProjectionAlgebra800.inner_e] <;>
    simp [e, rawP, Prod.ext_iff] <;>
    ring_nf <;> (try simp only [KerRealProjectionAlgebra800.invroot_sq]) <;> norm_num [Prod.ext_iff] <;> ring

set_option maxHeartbeats 800000 in
theorem projValue_rawP_3 (x : FieldValue) (i : Slot) :
    projValue 3 x i = rawP 3 (fun j => x j) i := by
  rcases i with ⟨t,i,k⟩
  fin_cases t <;> fin_cases i <;> fin_cases k <;>
    simp only [projValue, sectorBasis, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, rt, a, b,
      inner_add_right, inner_smul_right, inner_neg_right,
      KerRealProjectionAlgebra800.inner_e] <;>
    simp [e, rawP, Prod.ext_iff] <;>
    ring_nf <;> (try simp only [KerRealProjectionAlgebra800.invroot_sq]) <;> norm_num [Prod.ext_iff] <;> ring

set_option maxHeartbeats 800000 in
theorem projValue_rawP_4 (x : FieldValue) (i : Slot) :
    projValue 4 x i = rawP 4 (fun j => x j) i := by
  rcases i with ⟨t,i,k⟩
  fin_cases t <;> fin_cases i <;> fin_cases k <;>
    simp only [projValue, sectorBasis, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, rt, a, b,
      inner_add_right, inner_smul_right, inner_neg_right,
      KerRealProjectionAlgebra800.inner_e] <;>
    simp [e, rawP, Prod.ext_iff] <;>
    ring_nf <;> (try simp only [KerRealProjectionAlgebra800.invroot_sq]) <;> norm_num [Prod.ext_iff] <;> ring

theorem projValue_rawP (s : Fin 5) (x : FieldValue) (i : Slot) :
    projValue s x i = rawP s (fun j => x j) i := by
  fin_cases s
  · exact projValue_rawP_0 x i
  · exact projValue_rawP_1 x i
  · exact projValue_rawP_2 x i
  · exact projValue_rawP_3 x i
  · exact projValue_rawP_4 x i


theorem sum8 (f : Fin 8 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Fin.sum_univ_succ]
  <;> ring

theorem sum3 (f : Fin 3 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_succ]
  <;> ring

noncomputable def cross (v w : Value) : ℝ := ∑ r : Fin 8, ∑ k : Fin 3, v r k * w r k

theorem cross_add_left (v w u : Value) : cross (v+w) u = cross v u + cross w u := by
  simp [cross, add_mul, Finset.sum_add_distrib]

theorem density_add (v w : Value) :
    KWAlignedAugmentedSource.density (v+w) =
      KWAlignedAugmentedSource.density v + KWAlignedAugmentedSource.density w + 2*cross v w := by
  simp [KWAlignedAugmentedSource.density, cross, add_sq, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  <;> ring

set_option maxHeartbeats 800000 in
theorem cross_12 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : cross (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) = 0 := by
  simp only [cross, sum8, sum3]
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [rawP]
  <;> ring

set_option maxHeartbeats 800000 in
theorem cross_13 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : cross (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) = 0 := by
  simp only [cross, sum8, sum3]
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [rawP]
  <;> ring

set_option maxHeartbeats 800000 in
theorem cross_14 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : cross (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) = 0 := by
  simp only [cross, sum8, sum3]
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [rawP]
  <;> ring

set_option maxHeartbeats 800000 in
theorem cross_23 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : cross (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) = 0 := by
  simp only [cross, sum8, sum3]
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [rawP]
  <;> ring

set_option maxHeartbeats 800000 in
theorem cross_24 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : cross (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) = 0 := by
  simp only [cross, sum8, sum3]
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [rawP]
  <;> ring

set_option maxHeartbeats 800000 in
theorem cross_34 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : cross (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) = 0 := by
  simp only [cross, sum8, sum3]
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [rawP]
  <;> ring

theorem decompose_row_0 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 0 0 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 0 0 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 0 0 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 0 0 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 0 0 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_1 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 0 1 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 0 1 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 0 1 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 0 1 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 0 1 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_2 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 0 2 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 0 2 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 0 2 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 0 2 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 0 2 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_3 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 1 0 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 1 0 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 1 0 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 1 0 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 1 0 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_4 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 1 1 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 1 1 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 1 1 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 1 1 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 1 1 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_5 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 1 2 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 1 2 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 1 2 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 1 2 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 1 2 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_6 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 2 0 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 2 0 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 2 0 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 2 0 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 2 0 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_7 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 2 1 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 2 1 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 2 1 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 2 1 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 2 1 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_8 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 2 2 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 2 2 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 2 2 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 2 2 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 2 2 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_9 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 3 0 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 3 0 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 3 0 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 3 0 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 3 0 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_10 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 3 1 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 3 1 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 3 1 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 3 1 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 3 1 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_11 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 3 2 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 3 2 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 3 2 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 3 2 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 3 2 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_12 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 4 0 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 4 0 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 4 0 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 4 0 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 4 0 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_13 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 4 1 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 4 1 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 4 1 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 4 1 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 4 1 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_14 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 4 2 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 4 2 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 4 2 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 4 2 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 4 2 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_15 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 5 0 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 5 0 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 5 0 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 5 0 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 5 0 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_16 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 5 1 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 5 1 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 5 1 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 5 1 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 5 1 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_17 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 5 2 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 5 2 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 5 2 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 5 2 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 5 2 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_18 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 6 0 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 6 0 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 6 0 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 6 0 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 6 0 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_19 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 6 1 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 6 1 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 6 1 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 6 1 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 6 1 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_20 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 6 2 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 6 2 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 6 2 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 6 2 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 6 2 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_21 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 7 0 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 7 0 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 7 0 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 7 0 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 7 0 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_22 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 7 1 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 7 1 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 7 1 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 7 1 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 7 1 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem decompose_row_23 (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) : rawH g h p q (clearI x) (fun j => clearI (dx j)) 7 2 = (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) 7 2 + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) 7 2 + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) 7 2 + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) 7 2 := by
  simp only [rawH_row_0, rawH_row_1, rawH_row_2, rawH_row_3, rawH_row_4, rawH_row_5, rawH_row_6, rawH_row_7, rawH_row_8, rawH_row_9, rawH_row_10, rawH_row_11, rawH_row_12, rawH_row_13, rawH_row_14, rawH_row_15, rawH_row_16, rawH_row_17, rawH_row_18, rawH_row_19, rawH_row_20, rawH_row_21, rawH_row_22, rawH_row_23]
  simp [clearI, rawP]
  <;> ring

theorem rawH_decompose (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) :
    rawH g h p q (clearI x) (fun j => clearI (dx j)) =
      (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) + (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) + (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) + (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) := by
  funext r k
  fin_cases r <;> fin_cases k
  · exact decompose_row_0 g h p q x dx
  · exact decompose_row_1 g h p q x dx
  · exact decompose_row_2 g h p q x dx
  · exact decompose_row_3 g h p q x dx
  · exact decompose_row_4 g h p q x dx
  · exact decompose_row_5 g h p q x dx
  · exact decompose_row_6 g h p q x dx
  · exact decompose_row_7 g h p q x dx
  · exact decompose_row_8 g h p q x dx
  · exact decompose_row_9 g h p q x dx
  · exact decompose_row_10 g h p q x dx
  · exact decompose_row_11 g h p q x dx
  · exact decompose_row_12 g h p q x dx
  · exact decompose_row_13 g h p q x dx
  · exact decompose_row_14 g h p q x dx
  · exact decompose_row_15 g h p q x dx
  · exact decompose_row_16 g h p q x dx
  · exact decompose_row_17 g h p q x dx
  · exact decompose_row_18 g h p q x dx
  · exact decompose_row_19 g h p q x dx
  · exact decompose_row_20 g h p q x dx
  · exact decompose_row_21 g h p q x dx
  · exact decompose_row_22 g h p q x dx
  · exact decompose_row_23 g h p q x dx

theorem raw_gram (g : Vec) (h p q : ℝ) (x : Slot → ℝ) (dx : Fin 3 → Slot → ℝ) :
    KWAlignedAugmentedSource.density (rawH g h p q (clearI x) (fun j => clearI (dx j))) =
      KWAlignedAugmentedSource.density (rawH g h p q (rawP 1 x) (fun j => rawP 1 (dx j))) +
      KWAlignedAugmentedSource.density (rawH g h p q (rawP 2 x) (fun j => rawP 2 (dx j))) +
      KWAlignedAugmentedSource.density (rawH g h p q (rawP 3 x) (fun j => rawP 3 (dx j))) +
      KWAlignedAugmentedSource.density (rawH g h p q (rawP 4 x) (fun j => rawP 4 (dx j))) := by
  rw [rawH_decompose, density_add, density_add, density_add]
  simp only [cross_add_left, cross_12, cross_13, cross_14, cross_23, cross_24, cross_34]
  ring

open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3JetCarrier121 KWE3HExt146 KWTargetApproximation
open KWStaticKWDerivatives KWA3OutputL2
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology
theorem proj_differentiable (s : Fin 5) (f : Field) (z : SpatialPoint)
    (hf : DifferentiableAt ℝ f z) : DifferentiableAt ℝ (proj s f) z :=
  (projCLM s).differentiableAt.comp z hf

theorem firstJet_zeroOn (f : Field) (hzero : ∀ z ∈ spatialH, f z = 0)
    (z : SpatialPoint) (hz : z ∈ spatialH) (j : Fin 3) : firstJet f z j = 0 := by
  have hc : Continuous (fun t : ℝ => Function.update z j t) :=
    continuous_const.update j continuous_id
  have ht : Tendsto (fun t : ℝ => Function.update z j t) (𝓝 (z j)) (𝓝 z) := by
    simpa using hc.tendsto (z j)
  have he : f =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [openH.mem_nhds hz] with q hq
    exact hzero q hq
  simpa [firstJet, Function.comp_def] using (he.comp_tendsto ht).deriv_eq

theorem clearI_eq (x : Slot → ℝ) (hx : ∀ i, rawP 0 x i = 0) : clearI x = x := by
  funext i
  rcases i with ⟨t,i,k⟩
  have h0 := hx (0,0,k)
  have h3 := hx (1,3,k)
  fin_cases t <;> fin_cases i <;> fin_cases k <;> simp_all [clearI, rawP, Prod.ext_iff]

theorem hnorm_raw (d : Data) (f : Field) (z : SpatialPoint)
    (hf : DifferentiableAt ℝ f z) :
    hnorm d f z = KWAlignedAugmentedSource.density (rawH
      (fun j => KWStaticKWReconstruction.gradient (U d) j (insertTime 0 z))
      (Real.exp (-U d (insertTime 0 z))) (Pr d (insertTime 0 z)) (Pi d (insertTime 0 z))
      (fun i => f z i) (fun j i => firstJet f z j i)) := by
  have ha : sliceJets (decode f).1 z =
      (fun axis => Fin.cases (fun _ _ => 0)
        (fun j i k => firstJet f z j (0,i,k)) axis) := by
    funext axis i k
    refine Fin.cases ?_ (fun j => ?_) axis
    · rfl
    · exact firstJet_component f z j hf (0,i,k)
  have hb : sliceJets (decode f).2 z =
      (fun axis => Fin.cases (fun _ _ => 0)
        (fun j i k => firstJet f z j (1,i,k)) axis) := by
    funext axis i k
    refine Fin.cases ?_ (fun j => ?_) axis
    · rfl
    · exact firstJet_component f z j hf (1,i,k)
  unfold hnorm Hpt
  rw [pack_norm_sq]
  unfold transverse
  rw [ha, hb]
  rfl

theorem hnorm_proj_raw (d : Data) (s : Fin 5) (f : Field) (z : SpatialPoint)
    (hf : DifferentiableAt ℝ f z) :
    hnorm d (proj s f) z = KWAlignedAugmentedSource.density (rawH
      (fun j => KWStaticKWReconstruction.gradient (U d) j (insertTime 0 z))
      (Real.exp (-U d (insertTime 0 z))) (Pr d (insertTime 0 z)) (Pi d (insertTime 0 z))
      (rawP s (fun i => f z i)) (fun j => rawP s (fun i => firstJet f z j i))) := by
  rw [hnorm_raw d (proj s f) z (proj_differentiable s f z hf)]
  simp only [firstJet_proj s f z _ hf, proj, projValue_rawP]

theorem typeII_norm_split796
    (d : Data) (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hI : ∀ z ∈ spatialH, proj 0 f z = 0) :
    ∀ z ∈ spatialH, hnorm d f z =
      hnorm d (proj 1 f) z + hnorm d (proj 2 f) z +
      hnorm d (proj 3 f) z + hnorm d (proj 4 f) z := by
  intro z hz
  have hfd : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (openH.mem_nhds hz)).differentiableAt (by simp)
  have hv : clearI (fun i => f z i) = (fun i => f z i) := by
    apply clearI_eq
    intro i
    rw [← projValue_rawP]
    exact congrArg (fun v : FieldValue => v i) (hI z hz)
  have hj : ∀ j, clearI (fun i => firstJet f z j i) =
      (fun i => firstJet f z j i) := by
    intro j
    apply clearI_eq
    intro i
    rw [← projValue_rawP, ← firstJet_proj 0 f z j hfd,
      firstJet_zeroOn (proj 0 f) hI z hz j]
    rfl
  rw [hnorm_raw d f z hfd, hnorm_proj_raw d 1 f z hfd,
    hnorm_proj_raw d 2 f z hfd, hnorm_proj_raw d 3 f z hfd,
    hnorm_proj_raw d 4 f z hfd]
  simpa only [hv, hj] using raw_gram
    (fun j => KWStaticKWReconstruction.gradient (U d) j (insertTime 0 z))
    (Real.exp (-U d (insertTime 0 z))) (Pr d (insertTime 0 z)) (Pi d (insertTime 0 z))
    (fun i => f z i) (fun j i => firstJet f z j i)


end KerRealTypeIINormSplit804
