/-
Packet 078 frozen shared interface: the hemisphere chart, its cone, and the two
parameter domains.  Nothing here assumes measurability of an image, injectivity,
a Jacobian, a null set, a measure-preserving property or a normalisation.  Every
definition is literal: `nrot076` is the accepted 076 rotated unit vector and
`E3 = EuclideanSpace ℝ (Fin 3)` carries its actual Haar `volume`.
-/
import RotationInterface076

set_option autoImplicit false

noncomputable section

namespace KWHemisphere078

open MeasureTheory Measure Metric Set
open KWPhysPolar KWAngularCarrier KWRot076 KWDeriv075

/-- Chart parameter rectangle in `(h, φ)`: interior heights, longitude in `(-π, π)`. -/
def D078 : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi

/-- Cone parameter box in `(t, h, φ)`, as a subset of the ACTUAL space `E3`. -/
def C078 : Set E3 :=
  {q : E3 | 0 < q 0 ∧ q 0 < 1 ∧ 0 < q 1 ∧ q 1 < 1 ∧ -Real.pi < q 2 ∧ q 2 < Real.pi}

/-- The hemisphere chart `(h, φ) ↦ nrot076 h φ`. -/
def chart078 (p : ℝ × ℝ) : E3 := nrot076 p.1 p.2

/-- The cone map `(t, h, φ) ↦ t • nrot076 h φ`; `q 0` is an auxiliary cone radius. -/
def cone078 (q : E3) : E3 := (q 0) • nrot076 (q 1) (q 2)

@[simp] theorem chart078_apply (h φ : ℝ) : chart078 (h, φ) = nrot076 h φ := rfl

@[simp] theorem cone078_zero (q : E3) :
    cone078 q 0 = q 0 * (Real.cos (q 2) * s075 (q 1)) := by
  show q 0 * nrot076 (q 1) (q 2) 0 = _
  rw [nrot076_zero]

@[simp] theorem cone078_one (q : E3) :
    cone078 q 1 = q 0 * (Real.sin (q 2) * s075 (q 1)) := by
  show q 0 * nrot076 (q 1) (q 2) 1 = _
  rw [nrot076_one]

@[simp] theorem cone078_two (q : E3) : cone078 q 2 = q 0 * q 1 := by
  show q 0 * nrot076 (q 1) (q 2) 2 = _
  rw [nrot076_two]

theorem measurableSet_D078 : MeasurableSet D078 :=
  (measurableSet_Ioo).prod measurableSet_Ioo

theorem mem_C078_iff (q : E3) :
    q ∈ C078 ↔ 0 < q 0 ∧ q 0 < 1 ∧ 0 < q 1 ∧ q 1 < 1 ∧ -Real.pi < q 2 ∧ q 2 < Real.pi :=
  Iff.rfl

end KWHemisphere078
