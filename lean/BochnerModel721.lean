import ModelPotential717

/-!
The source X of Taubes I.2.5/I.2.7 for the m=2 model, as a concrete Lean
object over the unchanged 717 coefficient matrix Xmatrix (II.2.7, p15), and the
literal antecedent (I.2.7) |X| <= c0/t^2 as a Prop. Here t is the (0,infinity)
coordinate y = q 2 of the original product frame (717 modelConnection: the
y-component of the connection is zero; Taubes II.1.2). The bound is stated on
all of y>0, not only on the unit hemisphere.
The norm is the Euclidean operator norm on the fibre V = R^(8x3), as for W2;
since c0 is existential and V is finite-dimensional, any other fibre norm gives
an equivalent Prop. NO proof of XBound is given in this module: it is the
target of R2 and is recorded as NOT_REACHED. It is a Prop definition, not an
axiom, and nothing in this job assumes it.
-/
set_option autoImplicit false
noncomputable section
namespace KWBochnerModel721
open KWKerRealSourceBindCore717

/-- The m=2 model X at a point q of the original frame, as a fibre endomorphism. -/
def Xop (q : Space) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    ((EuclideanSpace.equiv (Fin 8 × Fin 3) ℝ).symm.toLinearMap.comp
      ((Matrix.toLin' (Xmatrix q)).comp
        (EuclideanSpace.equiv (Fin 8 × Fin 3) ℝ).toLinearMap))

/-- Taubes (I.2.7) at the m=2 model: |X| <= c0 / t^2 with t = y = q 2 > 0. -/
def XBound : Prop :=
  ∃ c0 : ℝ, 0 ≤ c0 ∧ ∀ q : Space, 0 < q 2 → ‖Xop q‖ ≤ c0 / (q 2) ^ 2

/-- Xop is the literal matrix action: its (r,c) matrix entry is Xmatrix q r c. -/
theorem Xop_apply_single (q : Space) (c r : Fin 8 × Fin 3) :
    Xop q (EuclideanSpace.single c 1) r = Xmatrix q r c := by
  simp [Xop, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single_apply]
  rfl

end KWBochnerModel721
