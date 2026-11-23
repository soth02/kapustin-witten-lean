import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary real distance algebra. No physical derivatives or PDE are asserted. -/
namespace KWGeometryBounds

noncomputable section

def radius (x w y p q : ℝ) : ℝ :=
  Real.sqrt ((x - p)^2 + (w - q)^2 + y^2)

theorem radius_sq (x w y p q : ℝ) :
    (radius x w y p q)^2 = (x-p)^2 + (w-q)^2 + y^2 := by
  unfold radius
  apply Real.sq_sqrt
  positivity

theorem height_le_radius (x w y p q : ℝ) : y ≤ radius x w y p q := by
  unfold radius
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (x-p), sq_nonneg (w-q)]

theorem radius_pos (x w y p q : ℝ) (hy : 0 < y) :
    0 < radius x w y p q :=
  lt_of_lt_of_le hy (height_le_radius x w y p q)

theorem normalized_height_bounds (x w y p q : ℝ) (hy : 0 < y) :
    0 ≤ y^2 / (radius x w y p q)^2 ∧
      y^2 / (radius x w y p q)^2 ≤ 1 := by
  have hr : 0 < (radius x w y p q)^2 := sq_pos_of_pos (radius_pos x w y p q hy)
  constructor
  · exact div_nonneg (sq_nonneg y) (le_of_lt hr)
  · apply (div_le_one hr).2
    rw [radius_sq]
    nlinarith [sq_nonneg (x-p), sq_nonneg (w-q)]

/-- The numerator identity underlying the pairwise radial gradient dot product.
This is coordinate algebra only; gradient identification is a separate obligation. -/
theorem pair_numerator_identity (x w y p q u v : ℝ) :
    2 * ((x-p)*(x-u) + (w-q)*(w-v) + y^2) =
      (radius x w y p q)^2 + (radius x w y u v)^2 -
        ((p-u)^2 + (q-v)^2) := by
  rw [radius_sq, radius_sq]
  ring

#print axioms normalized_height_bounds
#print axioms pair_numerator_identity
end
end KWGeometryBounds
