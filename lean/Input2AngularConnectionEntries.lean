import Input2AngularTables

set_option autoImplicit false
open Input2AngularForm
namespace Input2ConnectionEntries

theorem w00 (k b r s : ℝ) : tabW k b r s 0 0 = -r/(2*b) := rfl

theorem w01 (k b r s : ℝ) : tabW k b r s 0 1 = 0 := rfl

theorem w02 (k b r s : ℝ) : tabW k b r s 0 2 = -1/2 := rfl

theorem w03 (k b r s : ℝ) : tabW k b r s 0 3 = 0 := rfl

theorem w10 (k b r s : ℝ) : tabW k b r s 1 0 = 0 := rfl

theorem w11 (k b r s : ℝ) : tabW k b r s 1 1 = -r/(2*b) := rfl

theorem w12 (k b r s : ℝ) : tabW k b r s 1 2 = 0 := rfl

theorem w13 (k b r s : ℝ) : tabW k b r s 1 3 = -1/2 := rfl

theorem w20 (k b r s : ℝ) : tabW k b r s 2 0 = 1/2 := rfl

theorem w21 (k b r s : ℝ) : tabW k b r s 2 1 = 0 := rfl

theorem w22 (k b r s : ℝ) : tabW k b r s 2 2 = -r/(2*b) := rfl

theorem w23 (k b r s : ℝ) : tabW k b r s 2 3 = 0 := rfl

theorem w30 (k b r s : ℝ) : tabW k b r s 3 0 = 0 := rfl

theorem w31 (k b r s : ℝ) : tabW k b r s 3 1 = 1/2 := rfl

theorem w32 (k b r s : ℝ) : tabW k b r s 3 2 = 0 := rfl

theorem w33 (k b r s : ℝ) : tabW k b r s 3 3 = -r/(2*b) := rfl

end Input2ConnectionEntries
