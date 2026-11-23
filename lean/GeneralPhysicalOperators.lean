import PhysicalStructuralJet
import SpatialJetAssembly
import PhysicalJetGeometry

/-! Actual coordinate differential operators for the finite-root integral. -/
noncomputable section
open scoped BigOperators
namespace KWGeneralPhysicalOperators
open KWPhysicalPairCoefficient KWPhysicalJetGeometry KWSpatialJetAssembly KWPhysicalStructuralJet

def laplacian (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  deriv (deriv (fun z => fullAmplitude centers z w y)) x +
  deriv (deriv (fun z => fullAmplitude centers x z y)) w +
  deriv (deriv (fun z => fullAmplitude centers x w z)) y

def gradientSq (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  (deriv (fun z => fullAmplitude centers z w y) x)^2 +
  (deriv (fun z => fullAmplitude centers x z y) w)^2 +
  (deriv (fun z => fullAmplitude centers x w z) y)^2

def residual (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  fullAmplitude centers x w y * laplacian centers x w y -
    gradientSq centers x w y + planarPotential centers x w

theorem gradientSq_eq (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    gradientSq centers x w y =
      (physicalHeight centers x w y)^2 + 2*y*physicalHeight centers x w y *
        (∑ i : Fin centers.length, fullAmplitude (centers.eraseIdx i.val) x w y / R centers x w y i) +
      ∑ i : Fin centers.length, ∑ j : Fin centers.length,
        fullAmplitude (centers.eraseIdx i.val) x w y *
          fullAmplitude (centers.eraseIdx j.val) x w y * G centers x w y i j := by
  unfold gradientSq
  rw [physical_firstX_chain centers x w y hy, physical_firstW_chain centers x w y hy,
    physical_firstY_chain centers x w y hy]
  have h := physical_gradient_square centers x w y hy
    (fun i => fullAmplitude (centers.eraseIdx i.val) x w y) (physicalHeight centers x w y)
  simpa only [dX_eq centers x w y hy, dW_eq centers x w y hy,
    dY_eq centers x w y hy, R] using h

theorem double_sum_row (centers : List (ℝ × ℝ)) (x w y : ℝ)
    (weight : (ℝ × ℝ) → ℝ) :
    (∑ i : Fin centers.length, weight centers[i.val] *
      (∑ k : Fin (centers.eraseIdx i.val).length, weight (centers.eraseIdx i.val)[k.val] *
        fullAmplitude ((centers.eraseIdx i.val).eraseIdx k.val) x w y)) =
      ∑ i : Fin centers.length, ∑ j : Fin centers.length,
        weight centers[i.val] * weight centers[j.val] * mixed centers x w y i j := by
  simp_rw [← weighted_mixed_row centers x w y _ weight, Finset.mul_sum, mul_assoc]

theorem secondXX_structural (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun z => fullAmplitude centers z w y)) x =
      (∑ i : Fin centers.length, dXX centers x w y i * first centers x w y i) +
      (∑ i : Fin centers.length, ∑ j : Fin centers.length,
        dX centers x w y i * dX centers x w y j * mixed centers x w y i j) := by
  rw [physical_secondXX_chain centers x w y hy]
  have hd := double_sum_row centers x w y
    (fun p => (x-p.1) / KWGeometryBounds.radius x w y p.1 p.2)
  rw [hd]
  simp only [dX_eq centers x w y hy, dXX, R, first,
    KWPhysicalTwoRoot.radiusXX, heightMixed, heightSecond,
    physicalHeight, physicalHeightSecond, radii]

theorem secondWW_structural (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun z => fullAmplitude centers x z y)) w =
      (∑ i : Fin centers.length, dWW centers x w y i * first centers x w y i) +
      (∑ i : Fin centers.length, ∑ j : Fin centers.length,
        dW centers x w y i * dW centers x w y j * mixed centers x w y i j) := by
  rw [physical_secondWW_chain centers x w y hy]
  have hd := double_sum_row centers x w y
    (fun p => (w-p.2) / KWGeometryBounds.radius x w y p.1 p.2)
  rw [hd]
  simp only [dW_eq centers x w y hy, dWW, R, first,
    KWPhysicalTwoRoot.radiusWW, heightMixed, heightSecond,
    physicalHeight, physicalHeightSecond, radii]

theorem secondYY_structural (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun z => fullAmplitude centers x w z)) y =
      (∑ i : Fin centers.length, dYY centers x w y i * first centers x w y i) +
      (∑ i : Fin centers.length, ∑ j : Fin centers.length,
        dY centers x w y i * dY centers x w y j * mixed centers x w y i j) +
      2*(∑ i : Fin centers.length, dY centers x w y i * heightMixed centers x w y i) +
      heightSecond centers x w y := by
  rw [physical_secondYY_chain centers x w y hy]
  have hd := double_sum_row centers x w y
    (fun p => (y) / KWGeometryBounds.radius x w y p.1 p.2)
  rw [hd]
  simp only [dY_eq centers x w y hy, dYY, R, first,
    KWPhysicalTwoRoot.radiusYY, heightMixed, heightSecond,
    physicalHeight, physicalHeightSecond, radii]

/-- The actual physical Laplacian expressed in independent radius and height jets. -/
theorem laplacian_eq (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    laplacian centers x w y = heightSecond centers x w y +
      2*(∑ i : Fin centers.length, first centers x w y i / R centers x w y i) +
      2*y*(∑ i : Fin centers.length, heightMixed centers x w y i / R centers x w y i) +
      ∑ i : Fin centers.length, ∑ j : Fin centers.length,
        mixed centers x w y i j * G centers x w y i j := by
  have hs : (∑ i : Fin centers.length, dXX centers x w y i * first centers x w y i) +
      (∑ i : Fin centers.length, dWW centers x w y i * first centers x w y i) +
      (∑ i : Fin centers.length, dYY centers x w y i * first centers x w y i) =
      2*(∑ i : Fin centers.length, first centers x w y i / R centers x w y i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_mul, ← add_mul, radius_laplacian centers x w y hy i]
    ring
  have hd :
      (∑ i : Fin centers.length, ∑ j : Fin centers.length,
        dX centers x w y i*dX centers x w y j*mixed centers x w y i j) +
      (∑ i : Fin centers.length, ∑ j : Fin centers.length,
        dW centers x w y i*dW centers x w y j*mixed centers x w y i j) +
      (∑ i : Fin centers.length, ∑ j : Fin centers.length,
        dY centers x w y i*dY centers x w y j*mixed centers x w y i j) =
      ∑ i : Fin centers.length, ∑ j : Fin centers.length,
        mixed centers x w y i j * G centers x w y i j := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold G
    ring
  have ht : 2*(∑ i : Fin centers.length, dY centers x w y i * heightMixed centers x w y i) =
      2*y*(∑ i : Fin centers.length, heightMixed centers x w y i / R centers x w y i) := by
    simp_rw [dY_eq centers x w y hy]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold laplacian
  rw [secondXX_structural centers x w y hy, secondWW_structural centers x w y hy,
    secondYY_structural centers x w y hy]
  linarith [hs, hd, ht]

theorem gradientSq_structural (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    gradientSq centers x w y = (heightFirst centers x w y)^2 +
      2*y*heightFirst centers x w y *
        (∑ i : Fin centers.length, first centers x w y i / R centers x w y i) +
      ∑ i : Fin centers.length, ∑ j : Fin centers.length,
        first centers x w y i * first centers x w y j * G centers x w y i j :=
  gradientSq_eq centers x w y hy

#print axioms laplacian_eq
#print axioms gradientSq_structural
end KWGeneralPhysicalOperators
