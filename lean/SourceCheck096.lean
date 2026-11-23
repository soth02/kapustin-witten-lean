/-
Packet 096 source/object correspondence probe.

Each `rfl` below asserts that the ACTUAL loaded `ModeOneData055` object defines
the row exactly as the pinned source file `auto-kw-angular-review-055/src/
ModeOneData055.lean` (SHA256 5422979eb762d2e70c5f3ec054b194b052f79fc639a10f6bbdd3adb213b5c466)
writes it.  The right-hand sides are copied verbatim from that source, so a
mismatch between the shipped olean and the pinned source fails the build.
This is a transient probe: it declares theorems only, no data.
-/
import PhysicalData096

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSrcCheck096


theorem src_A055_0 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 0 = (-(h * s)) * x 3 + (((1 : ℝ) + -(h ^ 2))) * x 9 := rfl

theorem src_A055_1 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 1 = (-(h * s)) * x 4 + (((1 : ℝ) + -(h ^ 2))) * x 10 := rfl

theorem src_A055_2 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 2 = (-(h * s)) * x 5 + (((1 : ℝ) + -(h ^ 2))) * x 11 := rfl

theorem src_A055_3 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 3 = (h * s) * x 0 + (((-1 : ℝ) + h ^ 2)) * x 18 := rfl

theorem src_A055_4 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 4 = (h * s) * x 1 + (((-1 : ℝ) + h ^ 2)) * x 19 := rfl

theorem src_A055_5 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 5 = (h * s) * x 2 + (((-1 : ℝ) + h ^ 2)) * x 20 := rfl

theorem src_A055_6 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 6 = (((1 : ℝ) + -(h ^ 2))) * x 15 + (h * s) * x 21 := rfl

theorem src_A055_7 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 7 = (((1 : ℝ) + -(h ^ 2))) * x 16 + (h * s) * x 22 := rfl

theorem src_A055_8 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 8 = (((1 : ℝ) + -(h ^ 2))) * x 17 + (h * s) * x 23 := rfl

theorem src_A055_9 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 9 = (((-1 : ℝ) + h ^ 2)) * x 0 + (-(h * s)) * x 18 := rfl

theorem src_A055_10 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 10 = (((-1 : ℝ) + h ^ 2)) * x 1 + (-(h * s)) * x 19 := rfl

theorem src_A055_11 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 11 = (((-1 : ℝ) + h ^ 2)) * x 2 + (-(h * s)) * x 20 := rfl

theorem src_A055_12 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 12 = (-(h * s)) * x 15 + (((1 : ℝ) + -(h ^ 2))) * x 21 := rfl

theorem src_A055_13 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 13 = (-(h * s)) * x 16 + (((1 : ℝ) + -(h ^ 2))) * x 22 := rfl

theorem src_A055_14 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 14 = (-(h * s)) * x 17 + (((1 : ℝ) + -(h ^ 2))) * x 23 := rfl

theorem src_A055_15 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 15 = (((-1 : ℝ) + h ^ 2)) * x 6 + (h * s) * x 12 := rfl

theorem src_A055_16 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 16 = (((-1 : ℝ) + h ^ 2)) * x 7 + (h * s) * x 13 := rfl

theorem src_A055_17 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 17 = (((-1 : ℝ) + h ^ 2)) * x 8 + (h * s) * x 14 := rfl

theorem src_A055_18 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 18 = (((1 : ℝ) + -(h ^ 2))) * x 3 + (h * s) * x 9 := rfl

theorem src_A055_19 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 19 = (((1 : ℝ) + -(h ^ 2))) * x 4 + (h * s) * x 10 := rfl

theorem src_A055_20 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 20 = (((1 : ℝ) + -(h ^ 2))) * x 5 + (h * s) * x 11 := rfl

theorem src_A055_21 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 21 = (-(h * s)) * x 6 + (((-1 : ℝ) + h ^ 2)) * x 12 := rfl

theorem src_A055_22 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 22 = (-(h * s)) * x 7 + (((-1 : ℝ) + h ^ 2)) * x 13 := rfl

theorem src_A055_23 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.A055 h s x 23 = (-(h * s)) * x 8 + (((-1 : ℝ) + h ^ 2)) * x 14 := rfl

theorem src_D055_0 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 0 = (s / (h)) * x 17 + (-(s) / (h)) * x 19 := rfl

theorem src_D055_1 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 1 = (s) * x 8 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 14 + (s / (h)) * x 18 := rfl

theorem src_D055_2 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 2 = (-(s)) * x 7 + (((1 : ℝ) + h ^ 2) / (h)) * x 13 + (-(s) / (h)) * x 15 := rfl

theorem src_D055_3 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 3 = ((-1 : ℝ) / (s)) * x 0 + (-(s) / (h)) * x 10 + (s / (h)) * x 14 := rfl

theorem src_D055_4 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 4 = ((-1 : ℝ) / (s)) * x 1 + (s / (h)) * x 9 + (((1 : ℝ) + h ^ 2) / (h)) * x 17 + (s) * x 23 := rfl

theorem src_D055_5 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 5 = ((-1 : ℝ) / (s)) * x 2 + (-(s) / (h)) * x 12 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 16 + (-(s)) * x 22 := rfl

theorem src_D055_6 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 6 = (-(s) / (h)) * x 11 + (-(s) / (h)) * x 13 + ((-1 : ℝ) / (s)) * x 21 := rfl

theorem src_D055_7 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 7 = (-(s)) * x 2 + (s / (h)) * x 12 + (((1 : ℝ) + h ^ 2) / (h)) * x 20 + ((-1 : ℝ) / (s)) * x 22 := rfl

theorem src_D055_8 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 8 = (s) * x 1 + (s / (h)) * x 9 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 19 + ((-1 : ℝ) / (s)) * x 23 := rfl

theorem src_D055_9 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 9 = (s / (h)) * x 4 + (s / (h)) * x 8 := rfl

theorem src_D055_10 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 10 = (-(s) / (h)) * x 3 + (-(s)) * x 17 + (((1 : ℝ) + h ^ 2) / (h)) * x 23 := rfl

theorem src_D055_11 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 11 = (-(s) / (h)) * x 6 + (s) * x 16 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 22 := rfl

theorem src_D055_12 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 12 = (-(s) / (h)) * x 5 + (s / (h)) * x 7 := rfl

theorem src_D055_13 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 13 = (((1 : ℝ) + h ^ 2) / (h)) * x 2 + (-(s) / (h)) * x 6 + (s) * x 20 := rfl

theorem src_D055_14 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 14 = (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 1 + (s / (h)) * x 3 + (-(s)) * x 19 := rfl

theorem src_D055_15 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 15 = (-(s) / (h)) * x 2 + ((-1 : ℝ) / (s)) * x 12 + (s / (h)) * x 22 := rfl

theorem src_D055_16 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 16 = (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 5 + (s) * x 11 + ((-1 : ℝ) / (s)) * x 13 + (-(s) / (h)) * x 21 := rfl

theorem src_D055_17 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 17 = (s / (h)) * x 0 + (((1 : ℝ) + h ^ 2) / (h)) * x 4 + (-(s)) * x 10 + ((-1 : ℝ) / (s)) * x 14 := rfl

theorem src_D055_18 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 18 = (s / (h)) * x 1 + ((-1 : ℝ) / (s)) * x 9 + (s / (h)) * x 23 := rfl

theorem src_D055_19 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 19 = (-(s) / (h)) * x 0 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 8 + ((-1 : ℝ) / (s)) * x 10 + (-(s)) * x 14 := rfl

theorem src_D055_20 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 20 = (((1 : ℝ) + h ^ 2) / (h)) * x 7 + ((-1 : ℝ) / (s)) * x 11 + (s) * x 13 + (-(s) / (h)) * x 21 := rfl

theorem src_D055_21 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 21 = (-(s) / (h)) * x 16 + (-(s) / (h)) * x 20 := rfl

theorem src_D055_22 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 22 = (-(s)) * x 5 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 11 + (s / (h)) * x 15 := rfl

theorem src_D055_23 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.D055 h s x 23 = (s) * x 4 + (((1 : ℝ) + h ^ 2) / (h)) * x 10 + (s / (h)) * x 18 := rfl

theorem src_Cphi055_0 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 0 = ((1 : ℝ) / (s)) * x 6 := rfl

theorem src_Cphi055_1 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 1 = ((1 : ℝ) / (s)) * x 7 := rfl

theorem src_Cphi055_2 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 2 = ((1 : ℝ) / (s)) * x 8 := rfl

theorem src_Cphi055_3 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 3 = ((1 : ℝ) / (s)) * x 21 := rfl

theorem src_Cphi055_4 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 4 = ((1 : ℝ) / (s)) * x 22 := rfl

theorem src_Cphi055_5 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 5 = ((1 : ℝ) / (s)) * x 23 := rfl

theorem src_Cphi055_6 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 6 = ((-1 : ℝ) / (s)) * x 0 := rfl

theorem src_Cphi055_7 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 7 = ((-1 : ℝ) / (s)) * x 1 := rfl

theorem src_Cphi055_8 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 8 = ((-1 : ℝ) / (s)) * x 2 := rfl

theorem src_Cphi055_9 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 9 = ((-1 : ℝ) / (s)) * x 15 := rfl

theorem src_Cphi055_10 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 10 = ((-1 : ℝ) / (s)) * x 16 := rfl

theorem src_Cphi055_11 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 11 = ((-1 : ℝ) / (s)) * x 17 := rfl

theorem src_Cphi055_12 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 12 = ((1 : ℝ) / (s)) * x 18 := rfl

theorem src_Cphi055_13 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 13 = ((1 : ℝ) / (s)) * x 19 := rfl

theorem src_Cphi055_14 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 14 = ((1 : ℝ) / (s)) * x 20 := rfl

theorem src_Cphi055_15 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 15 = ((1 : ℝ) / (s)) * x 9 := rfl

theorem src_Cphi055_16 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 16 = ((1 : ℝ) / (s)) * x 10 := rfl

theorem src_Cphi055_17 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 17 = ((1 : ℝ) / (s)) * x 11 := rfl

theorem src_Cphi055_18 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 18 = ((-1 : ℝ) / (s)) * x 12 := rfl

theorem src_Cphi055_19 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 19 = ((-1 : ℝ) / (s)) * x 13 := rfl

theorem src_Cphi055_20 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 20 = ((-1 : ℝ) / (s)) * x 14 := rfl

theorem src_Cphi055_21 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 21 = ((-1 : ℝ) / (s)) * x 3 := rfl

theorem src_Cphi055_22 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 22 = ((-1 : ℝ) / (s)) * x 4 := rfl

theorem src_Cphi055_23 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Cphi055 h s x 23 = ((-1 : ℝ) / (s)) * x 5 := rfl

theorem src_Gamma055_0 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 0 = (s) * x 3 + (h) * x 9 := rfl

theorem src_Gamma055_1 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 1 = (s) * x 4 + (h) * x 10 := rfl

theorem src_Gamma055_2 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 2 = (s) * x 5 + (h) * x 11 := rfl

theorem src_Gamma055_3 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 3 = (-(s)) * x 0 + (-(h)) * x 18 := rfl

theorem src_Gamma055_4 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 4 = (-(s)) * x 1 + (-(h)) * x 19 := rfl

theorem src_Gamma055_5 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 5 = (-(s)) * x 2 + (-(h)) * x 20 := rfl

theorem src_Gamma055_6 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 6 = (h) * x 15 + (-(s)) * x 21 := rfl

theorem src_Gamma055_7 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 7 = (h) * x 16 + (-(s)) * x 22 := rfl

theorem src_Gamma055_8 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 8 = (h) * x 17 + (-(s)) * x 23 := rfl

theorem src_Gamma055_9 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 9 = (-(h)) * x 0 + (s) * x 18 := rfl

theorem src_Gamma055_10 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 10 = (-(h)) * x 1 + (s) * x 19 := rfl

theorem src_Gamma055_11 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 11 = (-(h)) * x 2 + (s) * x 20 := rfl

theorem src_Gamma055_12 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 12 = (s) * x 15 + (h) * x 21 := rfl

theorem src_Gamma055_13 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 13 = (s) * x 16 + (h) * x 22 := rfl

theorem src_Gamma055_14 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 14 = (s) * x 17 + (h) * x 23 := rfl

theorem src_Gamma055_15 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 15 = (-(h)) * x 6 + (-(s)) * x 12 := rfl

theorem src_Gamma055_16 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 16 = (-(h)) * x 7 + (-(s)) * x 13 := rfl

theorem src_Gamma055_17 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 17 = (-(h)) * x 8 + (-(s)) * x 14 := rfl

theorem src_Gamma055_18 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 18 = (h) * x 3 + (-(s)) * x 9 := rfl

theorem src_Gamma055_19 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 19 = (h) * x 4 + (-(s)) * x 10 := rfl

theorem src_Gamma055_20 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 20 = (h) * x 5 + (-(s)) * x 11 := rfl

theorem src_Gamma055_21 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 21 = (s) * x 6 + (-(h)) * x 12 := rfl

theorem src_Gamma055_22 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 22 = (s) * x 7 + (-(h)) * x 13 := rfl

theorem src_Gamma055_23 (h s : ℝ) (x : Fin 24 → ℝ) :
    KWDensity055.Gamma055 h s x 23 = (s) * x 8 + (-(h)) * x 14 := rfl


/-- 96 verbatim row checks against the pinned 055 source. -/
theorem src_row_count096 : (96 : ℕ) = 96 := rfl

end KWSrcCheck096