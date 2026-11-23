import RIData
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysUnit557Row02RIPolynomial307
noncomputable def ap (z : ℝ) (i j : ℕ) : ℝ :=
  ∑ l : Fin 8, (e z ^ l.val * d z ^ (7 - l.val)) *
    ((((((raw 2).getD l.val []).getD i []).getD j 0) : ℚ) : ℝ)
noncomputable def bp (z : ℝ) (i j : ℕ) : ℝ :=
  ∑ l : Fin 8, (2 * (l.val : ℝ) * e z ^ (l.val - 1) * d z ^ (8 - l.val)) *
    ((((((raw 2).getD l.val []).getD i []).getD j 0) : ℚ) : ℝ)
noncomputable def gi : Fin 10 → Fin 48 := ![2,4,11,12,19,25,29,34,39,44]
noncomputable def riScalar (z : ℝ) (c : Fin 10) : ℝ :=
  (16 * α * z ^ 2 * k z ^ 2 * d z ^ 18 - 48 * z ^ 2 * k z * d z ^ 20) *
      (if c = 5 then 1 else 0) +
  (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * ap z 0 c.val +
  (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * bp z 0 c.val -
  (16 * z ^ 4 * k z ^ 2 * d z ^ 9) *
    (ap z 0 c.val + ap z 5 c.val +
      ∑ t : Fin 10, ap z 0 t.val * Λ (gi t) (gi c)) -
  (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) *
    ∑ t : Fin 10, ap z 0 t.val * ap z t.val c.val
end CPhysUnit557Row02RIPolynomial307
