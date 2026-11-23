import A3StaticCommutator
import A3RotationAction

/-! Actual finite matrix product rule in the original120-dimensional
Euclidean Hardy/derivative jet. The derivative-of-multiplier term is retained. -/
set_option autoImplicit false
noncomputable section
namespace KWA3LocalizedNormalizedEnergyJet
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA4FrameExtraction
open KWA3StaticCommutator KWA3NormIntegrals KWA3RotationAction
open KWStaticKWDerivatives (coordDeriv)
open scoped ContDiff
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

abbrev MatrixJet := Rot × (Fin 4 → Rot)

def matrixCorrection (M : Point → Rot) (v : Correction) : Correction :=
  (fun p i => (M p).mulVec (v.1 p i),fun p i => (M p).mulVec (v.2 p i))

def jetAction (c : MatrixJet) (z : JetValue) : JetValue :=
  (WithLp.equiv 2 _).symm fun i =>
    (∑ k : Fin 3, c.1 i.2.2.2 k*z (i.1,i.2.1,i.2.2.1,k)) +
    if h : i.1.val=0 then 0 else
      ∑ k : Fin 3, c.2 ⟨i.1.val-1,by omega⟩ i.2.2.2 k*z (0,i.2.1,i.2.2.1,k)

private def jetLinear : MatrixJet →ₗ[ℝ] JetValue →ₗ[ℝ] JetValue :=
  LinearMap.mk₂ ℝ jetAction
    (by intro a b z; ext i; simp [jetAction,add_mul,Finset.sum_add_distrib,Fin.sum_univ_three]; split_ifs <;> ring)
    (by intro r a z; ext i; simp [jetAction,Finset.mul_sum,mul_assoc,Fin.sum_univ_three]; split_ifs <;> ring)
    (by intro a z w; ext i; simp [jetAction,mul_add,Finset.sum_add_distrib,Fin.sum_univ_three]; split_ifs <;> ring)
    (by intro r a z; ext i; simp [jetAction,Finset.mul_sum,mul_left_comm,mul_assoc,Fin.sum_univ_three]; split_ifs <;> ring)

def boundedJetAction : MatrixJet →L[ℝ] JetValue →L[ℝ] JetValue :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (JetValue →ₗ[ℝ] JetValue) ≃ₗ[ℝ] (JetValue →L[ℝ] JetValue)).toLinearMap.comp
      jetLinear)

def matrixFirstJet (M : Point → Rot) (p : Point) : MatrixJet :=
  (M p,fun axis => p 3 • fderiv ℝ M p (coordinateVector axis))

theorem coefficient_matrixCorrection (M : Point → Rot) (v : Correction)
    (p : Point) (i : Slot) :
    coefficient (matrixCorrection M v) p i =
      ∑k : Fin 3,M p i.2.2 k*coefficient v p (i.1,i.2.1,k) := by
  by_cases hi : i.1=0 <;> simp [coefficient,matrixCorrection,hi,Matrix.mulVec,dotProduct]

theorem coordinate_line (p : Point) (axis : Fin 4) :
    HasDerivAt (fun t : ℝ => Function.update p axis t) (coordinateVector axis) (p axis) := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases hj : j=axis
  · subst j; simpa [coordinateVector] using hasDerivAt_id (p axis)
  · simpa [coordinateVector,Function.update_of_ne hj,Pi.single_eq_of_ne hj] using
      hasDerivAt_const (p axis) (p j)

theorem coordinate_matrix_product (M : Point → Rot) (v : Correction) (p : Point)
    (hM : DifferentiableAt ℝ M p) (hv : DifferentiableAt ℝ (correctionValue v) p)
    (i : Slot) (axis : Fin 4) :
    coordDeriv (fun q => coefficient (matrixCorrection M v) q i) p axis =
      ∑k : Fin 3, (M p i.2.2 k*coordDeriv (fun q => coefficient v q (i.1,i.2.1,k)) p axis+
        (fderiv ℝ M p (coordinateVector axis)) i.2.2 k*coefficient v p (i.1,i.2.1,k)) := by
  have hm := hM.hasFDerivAt.comp_hasDerivAt_of_eq (p axis) (coordinate_line p axis) (by simp)
  have hh (k : Fin 3) := ((coefficient_differentiable v p hv (i.1,i.2.1,k)).hasFDerivAt.comp_hasDerivAt_of_eq
    (p axis) (coordinate_line p axis) (by simp)).differentiableAt.hasDerivAt
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun k _ =>
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hm i.2.2) k).mul (hh k)))
  have he := hsum.deriv
  simp only [Function.update_eq_self] at he
  unfold coordDeriv
  simp_rw [coefficient_matrixCorrection]
  convert he using 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [Function.comp_apply,Function.update_eq_self,KWStaticKWDerivatives.slice]
  exact add_comm _ _

theorem energyJet_matrix_product (M : Point → Rot) (v : Correction) (p : Point)
    (hp : p∈halfSpace) (hM : DifferentiableAt ℝ M p)
    (hv : DifferentiableAt ℝ (correctionValue v) p) :
    energyJet 0 (matrixCorrection M v) p =
      boundedJetAction (matrixFirstJet M p) (energyJet 0 v p) := by
  ext i
  rcases i with ⟨i,a⟩
  change energyJet 0 (matrixCorrection M v) p (i,a)=jetAction (matrixFirstJet M p) (energyJet 0 v p) (i,a)
  refine Fin.cases ?_ (fun axis => ?_) i
  · change coefficient (weightedCorrection 0 (matrixCorrection M v)) p a /p 3 =
      (∑k : Fin 3,M p a.2.2 k*energyJet 0 v p (0,a.1,a.2.1,k))+0
    simp only [add_zero,weightedCorrection_zero,energyJet_hardy,coefficient_matrixCorrection]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · change coordDeriv (fun q=>coefficient (weightedCorrection 0 (matrixCorrection M v)) q a) p axis =
      (∑k : Fin 3,M p a.2.2 k*energyJet 0 v p (axis.succ,a.1,a.2.1,k))+
      ∑k : Fin 3,(p 3*(fderiv ℝ M p (coordinateVector axis)) a.2.2 k)*energyJet 0 v p (0,a.1,a.2.1,k)
    simp only [energyJet_derivative,energyJet_hardy,weightedCorrection_zero]
    rw [coordinate_matrix_product M v p hM hv]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hy : p 3≠0 := ne_of_gt hp
    field_simp
    ring

end KWA3LocalizedNormalizedEnergyJet
