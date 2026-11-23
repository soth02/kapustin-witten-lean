import KerRealNestedLinear880
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWRegularityImports KWE3HExt146 KWTargetApproximation KWStaticKWAlgebra
open KerRealFirstOrderDictionary870
open scoped ContDiff Topology
namespace KerRealNestedOperatorCompletion880

theorem pot_add_0_0 (A P : Fields) (v w : RV) :
    pot A P (v+w) 0 0 = (pot A P v + pot A P w) 0 0 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_0_0
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_0_0
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_0_0
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 0 0 = pot A P v 0 0 + pot A P w 0 0
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_0_0 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 0 0) z := by
  rw [KerRealPotentialLeibniz874.scalar_0_0]
  fun_prop

theorem pot_add_0_1 (A P : Fields) (v w : RV) :
    pot A P (v+w) 0 1 = (pot A P v + pot A P w) 0 1 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_0_1
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_0_1
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_0_1
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 0 1 = pot A P v 0 1 + pot A P w 0 1
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_0_1 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 0 1) z := by
  rw [KerRealPotentialLeibniz874.scalar_0_1]
  fun_prop

theorem pot_add_0_2 (A P : Fields) (v w : RV) :
    pot A P (v+w) 0 2 = (pot A P v + pot A P w) 0 2 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_0_2
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_0_2
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_0_2
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 0 2 = pot A P v 0 2 + pot A P w 0 2
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_0_2 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 0 2) z := by
  rw [KerRealPotentialLeibniz874.scalar_0_2]
  fun_prop

theorem pot_add_1_0 (A P : Fields) (v w : RV) :
    pot A P (v+w) 1 0 = (pot A P v + pot A P w) 1 0 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_1_0
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_1_0
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_1_0
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 1 0 = pot A P v 1 0 + pot A P w 1 0
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_1_0 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 1 0) z := by
  rw [KerRealPotentialLeibniz874.scalar_1_0]
  fun_prop

theorem pot_add_1_1 (A P : Fields) (v w : RV) :
    pot A P (v+w) 1 1 = (pot A P v + pot A P w) 1 1 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_1_1
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_1_1
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_1_1
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 1 1 = pot A P v 1 1 + pot A P w 1 1
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_1_1 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 1 1) z := by
  rw [KerRealPotentialLeibniz874.scalar_1_1]
  fun_prop

theorem pot_add_1_2 (A P : Fields) (v w : RV) :
    pot A P (v+w) 1 2 = (pot A P v + pot A P w) 1 2 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_1_2
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_1_2
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_1_2
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 1 2 = pot A P v 1 2 + pot A P w 1 2
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_1_2 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 1 2) z := by
  rw [KerRealPotentialLeibniz874.scalar_1_2]
  fun_prop

theorem pot_add_2_0 (A P : Fields) (v w : RV) :
    pot A P (v+w) 2 0 = (pot A P v + pot A P w) 2 0 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_2_0
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_2_0
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_2_0
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 2 0 = pot A P v 2 0 + pot A P w 2 0
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_2_0 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 2 0) z := by
  rw [KerRealPotentialLeibniz874.scalar_2_0]
  fun_prop

theorem pot_add_2_1 (A P : Fields) (v w : RV) :
    pot A P (v+w) 2 1 = (pot A P v + pot A P w) 2 1 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_2_1
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_2_1
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_2_1
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 2 1 = pot A P v 2 1 + pot A P w 2 1
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_2_1 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 2 1) z := by
  rw [KerRealPotentialLeibniz874.scalar_2_1]
  fun_prop

theorem pot_add_2_2 (A P : Fields) (v w : RV) :
    pot A P (v+w) 2 2 = (pot A P v + pot A P w) 2 2 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_2_2
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_2_2
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_2_2
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 2 2 = pot A P v 2 2 + pot A P w 2 2
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_2_2 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 2 2) z := by
  rw [KerRealPotentialLeibniz874.scalar_2_2]
  fun_prop

theorem pot_add_3_0 (A P : Fields) (v w : RV) :
    pot A P (v+w) 3 0 = (pot A P v + pot A P w) 3 0 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_3_0
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_3_0
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_3_0
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 3 0 = pot A P v 3 0 + pot A P w 3 0
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_3_0 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 3 0) z := by
  rw [KerRealPotentialLeibniz874.scalar_3_0]
  fun_prop

theorem pot_add_3_1 (A P : Fields) (v w : RV) :
    pot A P (v+w) 3 1 = (pot A P v + pot A P w) 3 1 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_3_1
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_3_1
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_3_1
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 3 1 = pot A P v 3 1 + pot A P w 3 1
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_3_1 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 3 1) z := by
  rw [KerRealPotentialLeibniz874.scalar_3_1]
  fun_prop

theorem pot_add_3_2 (A P : Fields) (v w : RV) :
    pot A P (v+w) 3 2 = (pot A P v + pot A P w) 3 2 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_3_2
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_3_2
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_3_2
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 3 2 = pot A P v 3 2 + pot A P w 3 2
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_3_2 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 3 2) z := by
  rw [KerRealPotentialLeibniz874.scalar_3_2]
  fun_prop

theorem pot_add_4_0 (A P : Fields) (v w : RV) :
    pot A P (v+w) 4 0 = (pot A P v + pot A P w) 4 0 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_4_0
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_4_0
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_4_0
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 4 0 = pot A P v 4 0 + pot A P w 4 0
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_4_0 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 4 0) z := by
  rw [KerRealPotentialLeibniz874.scalar_4_0]
  fun_prop

theorem pot_add_4_1 (A P : Fields) (v w : RV) :
    pot A P (v+w) 4 1 = (pot A P v + pot A P w) 4 1 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_4_1
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_4_1
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_4_1
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 4 1 = pot A P v 4 1 + pot A P w 4 1
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_4_1 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 4 1) z := by
  rw [KerRealPotentialLeibniz874.scalar_4_1]
  fun_prop

theorem pot_add_4_2 (A P : Fields) (v w : RV) :
    pot A P (v+w) 4 2 = (pot A P v + pot A P w) 4 2 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_4_2
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_4_2
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_4_2
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 4 2 = pot A P v 4 2 + pot A P w 4 2
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_4_2 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 4 2) z := by
  rw [KerRealPotentialLeibniz874.scalar_4_2]
  fun_prop

theorem pot_add_5_0 (A P : Fields) (v w : RV) :
    pot A P (v+w) 5 0 = (pot A P v + pot A P w) 5 0 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_5_0
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_5_0
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_5_0
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 5 0 = pot A P v 5 0 + pot A P w 5 0
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_5_0 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 5 0) z := by
  rw [KerRealPotentialLeibniz874.scalar_5_0]
  fun_prop

theorem pot_add_5_1 (A P : Fields) (v w : RV) :
    pot A P (v+w) 5 1 = (pot A P v + pot A P w) 5 1 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_5_1
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_5_1
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_5_1
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 5 1 = pot A P v 5 1 + pot A P w 5 1
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_5_1 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 5 1) z := by
  rw [KerRealPotentialLeibniz874.scalar_5_1]
  fun_prop

theorem pot_add_5_2 (A P : Fields) (v w : RV) :
    pot A P (v+w) 5 2 = (pot A P v + pot A P w) 5 2 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_5_2
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_5_2
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_5_2
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 5 2 = pot A P v 5 2 + pot A P w 5 2
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_5_2 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 5 2) z := by
  rw [KerRealPotentialLeibniz874.scalar_5_2]
  fun_prop

theorem pot_add_6_0 (A P : Fields) (v w : RV) :
    pot A P (v+w) 6 0 = (pot A P v + pot A P w) 6 0 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_6_0
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_6_0
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_6_0
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 6 0 = pot A P v 6 0 + pot A P w 6 0
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_6_0 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 6 0) z := by
  rw [KerRealPotentialLeibniz874.scalar_6_0]
  fun_prop

theorem pot_add_6_1 (A P : Fields) (v w : RV) :
    pot A P (v+w) 6 1 = (pot A P v + pot A P w) 6 1 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_6_1
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_6_1
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_6_1
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 6 1 = pot A P v 6 1 + pot A P w 6 1
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_6_1 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 6 1) z := by
  rw [KerRealPotentialLeibniz874.scalar_6_1]
  fun_prop

theorem pot_add_6_2 (A P : Fields) (v w : RV) :
    pot A P (v+w) 6 2 = (pot A P v + pot A P w) 6 2 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_6_2
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_6_2
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_6_2
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 6 2 = pot A P v 6 2 + pot A P w 6 2
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_6_2 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 6 2) z := by
  rw [KerRealPotentialLeibniz874.scalar_6_2]
  fun_prop

theorem pot_add_7_0 (A P : Fields) (v w : RV) :
    pot A P (v+w) 7 0 = (pot A P v + pot A P w) 7 0 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_7_0
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_7_0
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_7_0
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 7 0 = pot A P v 7 0 + pot A P w 7 0
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_7_0 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 7 0) z := by
  rw [KerRealPotentialLeibniz874.scalar_7_0]
  fun_prop

theorem pot_add_7_1 (A P : Fields) (v w : RV) :
    pot A P (v+w) 7 1 = (pot A P v + pot A P w) 7 1 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_7_1
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_7_1
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_7_1
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 7 1 = pot A P v 7 1 + pot A P w 7 1
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_7_1 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 7 1) z := by
  rw [KerRealPotentialLeibniz874.scalar_7_1]
  fun_prop

theorem pot_add_7_2 (A P : Fields) (v w : RV) :
    pot A P (v+w) 7 2 = (pot A P v + pot A P w) 7 2 := by
  have hsum := congrFun (KerRealPotentialLeibniz874.scalar_7_2
    (fun _ => A) (fun _ => P) (fun _ => v+w)) (0 : SpatialPoint)
  have hv := congrFun (KerRealPotentialLeibniz874.scalar_7_2
    (fun _ => A) (fun _ => P) (fun _ => v)) (0 : SpatialPoint)
  have hw := congrFun (KerRealPotentialLeibniz874.scalar_7_2
    (fun _ => A) (fun _ => P) (fun _ => w)) (0 : SpatialPoint)
  change pot A P (v+w) 7 2 = pot A P v 7 2 + pot A P w 7 2
  rw [hsum, hv, hw]
  simp only [Pi.add_apply]
  ring

theorem pot_diff_7_2 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) 7 2) z := by
  rw [KerRealPotentialLeibniz874.scalar_7_2]
  fun_prop

theorem pot_add (A P : Fields) (v w : RV) :
    pot A P (v+w) = pot A P v + pot A P w := by
  funext r k
  fin_cases r <;> fin_cases k
  · exact pot_add_0_0 A P v w
  · exact pot_add_0_1 A P v w
  · exact pot_add_0_2 A P v w
  · exact pot_add_1_0 A P v w
  · exact pot_add_1_1 A P v w
  · exact pot_add_1_2 A P v w
  · exact pot_add_2_0 A P v w
  · exact pot_add_2_1 A P v w
  · exact pot_add_2_2 A P v w
  · exact pot_add_3_0 A P v w
  · exact pot_add_3_1 A P v w
  · exact pot_add_3_2 A P v w
  · exact pot_add_4_0 A P v w
  · exact pot_add_4_1 A P v w
  · exact pot_add_4_2 A P v w
  · exact pot_add_5_0 A P v w
  · exact pot_add_5_1 A P v w
  · exact pot_add_5_2 A P v w
  · exact pot_add_6_0 A P v w
  · exact pot_add_6_1 A P v w
  · exact pot_add_6_2 A P v w
  · exact pot_add_7_0 A P v w
  · exact pot_add_7_1 A P v w
  · exact pot_add_7_2 A P v w

theorem pot_differentiable (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z)
    (r : Fin 8) (k : Fin 3) :
    DifferentiableAt ℝ (fun q => pot (A q) (P q) (v q) r k) z := by
  fin_cases r <;> fin_cases k
  · exact pot_diff_0_0 A P v z hA hP hv
  · exact pot_diff_0_1 A P v z hA hP hv
  · exact pot_diff_0_2 A P v z hA hP hv
  · exact pot_diff_1_0 A P v z hA hP hv
  · exact pot_diff_1_1 A P v z hA hP hv
  · exact pot_diff_1_2 A P v z hA hP hv
  · exact pot_diff_2_0 A P v z hA hP hv
  · exact pot_diff_2_1 A P v z hA hP hv
  · exact pot_diff_2_2 A P v z hA hP hv
  · exact pot_diff_3_0 A P v z hA hP hv
  · exact pot_diff_3_1 A P v z hA hP hv
  · exact pot_diff_3_2 A P v z hA hP hv
  · exact pot_diff_4_0 A P v z hA hP hv
  · exact pot_diff_4_1 A P v z hA hP hv
  · exact pot_diff_4_2 A P v z hA hP hv
  · exact pot_diff_5_0 A P v z hA hP hv
  · exact pot_diff_5_1 A P v z hA hP hv
  · exact pot_diff_5_2 A P v z hA hP hv
  · exact pot_diff_6_0 A P v z hA hP hv
  · exact pot_diff_6_1 A P v z hA hP hv
  · exact pot_diff_6_2 A P v z hA hP hv
  · exact pot_diff_7_0 A P v z hA hP hv
  · exact pot_diff_7_1 A P v z hA hP hv
  · exact pot_diff_7_2 A P v z hA hP hv

end KerRealNestedOperatorCompletion880
