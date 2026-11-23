/-
Packet 076, helper lane a: **the frame rotation `UH076` is a Hilbert isometry**.

`UH076 φ` is the literal composite `lift073 ∘ U065 φ ∘ flat076` frozen in the shared
interface.  Nothing here supplies a free isometry: every statement below is proved
from the literal 24-entry table `KWPole065.J065` and the literal finite Rodrigues
expression `KWPole065.U065`.

Route (no exponential series, no spectral theory): `J065` is a signed partial
permutation supported on the twelve slots `{0,1,2,9,10,11,12,13,14,21,22,23}`, paired
as `(0,21) (1,22) (2,23) (9,12) (10,13) (11,14)`.  On each pair `U065 φ` is the literal
plane rotation by `φ`, and off the support `J065 = 0` so `U065 φ` is the identity.
Hence the flat sums `∑ (U a)²` and `∑ (U a)(U b)` are preserved, and the accepted
`lift073_norm_sq` / `lift073_inner` transport this to the actual `ValueVec` norm and
inner product.
-/
import RotationInterface076

set_option autoImplicit false

noncomputable section

namespace KWLaneA076

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

open KWDeriv075
open KWRot076

/-! ## 1. The literal `J065` table, slot by slot -/

theorem jv0 (x : Fin 24 → ℝ) : J065 x 0 = x 21 := rfl
theorem jv1 (x : Fin 24 → ℝ) : J065 x 1 = x 22 := rfl
theorem jv2 (x : Fin 24 → ℝ) : J065 x 2 = x 23 := rfl
theorem jv3 (x : Fin 24 → ℝ) : J065 x 3 = 0 := rfl
theorem jv4 (x : Fin 24 → ℝ) : J065 x 4 = 0 := rfl
theorem jv5 (x : Fin 24 → ℝ) : J065 x 5 = 0 := rfl
theorem jv6 (x : Fin 24 → ℝ) : J065 x 6 = 0 := rfl
theorem jv7 (x : Fin 24 → ℝ) : J065 x 7 = 0 := rfl
theorem jv8 (x : Fin 24 → ℝ) : J065 x 8 = 0 := rfl
theorem jv9 (x : Fin 24 → ℝ) : J065 x 9 = -x 12 := rfl
theorem jv10 (x : Fin 24 → ℝ) : J065 x 10 = -x 13 := rfl
theorem jv11 (x : Fin 24 → ℝ) : J065 x 11 = -x 14 := rfl
theorem jv12 (x : Fin 24 → ℝ) : J065 x 12 = x 9 := rfl
theorem jv13 (x : Fin 24 → ℝ) : J065 x 13 = x 10 := rfl
theorem jv14 (x : Fin 24 → ℝ) : J065 x 14 = x 11 := rfl
theorem jv15 (x : Fin 24 → ℝ) : J065 x 15 = 0 := rfl
theorem jv16 (x : Fin 24 → ℝ) : J065 x 16 = 0 := rfl
theorem jv17 (x : Fin 24 → ℝ) : J065 x 17 = 0 := rfl
theorem jv18 (x : Fin 24 → ℝ) : J065 x 18 = 0 := rfl
theorem jv19 (x : Fin 24 → ℝ) : J065 x 19 = 0 := rfl
theorem jv20 (x : Fin 24 → ℝ) : J065 x 20 = 0 := rfl
theorem jv21 (x : Fin 24 → ℝ) : J065 x 21 = -x 0 := rfl
theorem jv22 (x : Fin 24 → ℝ) : J065 x 22 = -x 1 := rfl
theorem jv23 (x : Fin 24 → ℝ) : J065 x 23 = -x 2 := rfl

/-! ## 2. The `Fin 24` sum expansion -/

theorem sum24 (f : Fin 24 → ℝ) : ∑ j : Fin 24, f j =
    f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15
      +f 16+f 17+f 18+f 19+f 20+f 21+f 22+f 23 := by
  simp [Fin.sum_univ_succ]
  ring

/-! ## 3. The two flat conservation laws -/

theorem sumU_sq (φ : ℝ) (a : Fin 24 → ℝ) :
    ∑ j : Fin 24, (U065 φ a j) ^ 2 = ∑ j : Fin 24, (a j) ^ 2 := by
  simp only [U065, sum24, jv0, jv1, jv2, jv3, jv4, jv5, jv6, jv7, jv8, jv9, jv10,
    jv11, jv12, jv13, jv14, jv15, jv16, jv17, jv18, jv19, jv20, jv21, jv22, jv23]
  linear_combination (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 9 ^ 2 + a 10 ^ 2 + a 11 ^ 2
    + a 12 ^ 2 + a 13 ^ 2 + a 14 ^ 2 + a 21 ^ 2 + a 22 ^ 2 + a 23 ^ 2)
    * Real.sin_sq_add_cos_sq φ

theorem sumU_mul (φ : ℝ) (a b : Fin 24 → ℝ) :
    ∑ j : Fin 24, U065 φ a j * U065 φ b j = ∑ j : Fin 24, a j * b j := by
  simp only [U065, sum24, jv0, jv1, jv2, jv3, jv4, jv5, jv6, jv7, jv8, jv9, jv10,
    jv11, jv12, jv13, jv14, jv15, jv16, jv17, jv18, jv19, jv20, jv21, jv22, jv23]
  linear_combination (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 9 * b 9 + a 10 * b 10
    + a 11 * b 11 + a 12 * b 12 + a 13 * b 13 + a 14 * b 14 + a 21 * b 21
    + a 22 * b 22 + a 23 * b 23) * Real.sin_sq_add_cos_sq φ

/-! ## 4. `UH076` is an isometry of the actual value carrier -/

theorem UH076_norm_sq (φ : ℝ) (x : ValueVec) : ‖UH076 φ x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [UH076, lift073_norm_sq, sumU_sq, ← lift073_norm_sq (flat076 x), lift073_flat076]

theorem UH076_inner (φ : ℝ) (x y : ValueVec) :
    (@inner ℝ _ _ (UH076 φ x) (UH076 φ y)) = (@inner ℝ _ _ x y) := by
  rw [UH076, UH076, lift073_inner, sumU_mul,
    ← lift073_inner (flat076 x) (flat076 y), lift073_flat076, lift073_flat076]

theorem UH076_norm (φ : ℝ) (x : ValueVec) : ‖UH076 φ x‖ = ‖x‖ := by
  have h := UH076_norm_sq φ x
  have h0 : (0:ℝ) ≤ ‖UH076 φ x‖ := norm_nonneg _
  have h1 : (0:ℝ) ≤ ‖x‖ := norm_nonneg _
  nlinarith [h, h0, h1]

/-! ## 5. Linearity -/

theorem J065_addF (x y : Fin 24 → ℝ) :
    J065 (fun j => x j + y j) = fun j => J065 x j + J065 y j := by
  funext i
  fin_cases i <;>
    first
      | rfl
      | exact neg_add _ _
      | exact (add_zero (0:ℝ)).symm

theorem J065_smulF (c : ℝ) (x : Fin 24 → ℝ) :
    J065 (fun j => c * x j) = fun j => c * J065 x j := by
  funext i
  fin_cases i <;>
    first
      | rfl
      | exact (mul_neg _ _).symm
      | exact (mul_zero c).symm

theorem U065_addF (φ : ℝ) (x y : Fin 24 → ℝ) :
    U065 φ (fun j => x j + y j) = fun j => U065 φ x j + U065 φ y j := by
  funext i
  simp only [U065, J065_addF]
  ring

theorem U065_smulF (φ c : ℝ) (x : Fin 24 → ℝ) :
    U065 φ (fun j => c * x j) = fun j => c * U065 φ x j := by
  funext i
  simp only [U065, J065_smulF]
  ring

theorem flat076_add (x y : ValueVec) :
    flat076 (x + y) = fun j => flat076 x j + flat076 y j := rfl

theorem flat076_smul (c : ℝ) (x : ValueVec) :
    flat076 (c • x) = fun j => c * flat076 x j := rfl

theorem UH076_add (φ : ℝ) (x y : ValueVec) :
    UH076 φ (x + y) = UH076 φ x + UH076 φ y := by
  rw [UH076, UH076, UH076, flat076_add, U065_addF, lift073_add]

theorem UH076_smul (φ c : ℝ) (x : ValueVec) :
    UH076 φ (c • x) = c • UH076 φ x := by
  rw [UH076, UH076, flat076_smul, U065_smulF, lift073_smul]

/-! ## 6. The pair-phase cancellation (no intertwining premise is needed) -/

theorem phase_pair_flat (c s : ℝ) (p q : Fin 24 → ℝ) :
    (∑ j : Fin 24, (c * p j - s * q j) ^ 2) + (∑ j : Fin 24, (s * p j + c * q j) ^ 2)
      = (s ^ 2 + c ^ 2) * ((∑ j : Fin 24, (p j) ^ 2) + (∑ j : Fin 24, (q j) ^ 2)) := by
  simp only [sum24]
  ring

theorem pair_phase076 (φ : ℝ) (u v : Fin 24 → ℝ) :
    (∑ j : Fin 24, (Real.cos φ * U065 φ u j - Real.sin φ * U065 φ v j) ^ 2)
      + (∑ j : Fin 24, (Real.sin φ * U065 φ u j + Real.cos φ * U065 φ v j) ^ 2)
      = (∑ j : Fin 24, (u j) ^ 2) + (∑ j : Fin 24, (v j) ^ 2) := by
  rw [phase_pair_flat (Real.cos φ) (Real.sin φ) (U065 φ u) (U065 φ v),
    sumU_sq, sumU_sq, Real.sin_sq_add_cos_sq, one_mul]

/-! ## 7. CONTROL: the rotation is not the identity, so sections 4-6 are not vacuous -/

/-- A mixed literal fixture (the ramp `j+1`), neither constant nor single-slot. -/
noncomputable def ctrlA076 : Fin 24 → ℝ := fun j => (j.val : ℝ) + 1

theorem ctrlA076_zero : ctrlA076 0 = 1 := by norm_num [ctrlA076]
theorem ctrlA076_21 : ctrlA076 21 = 22 := by
  have hv : ((21 : Fin 24) : ℕ) = 21 := rfl
  simp only [ctrlA076, hv]
  norm_num

/-- At `φ = π/2` the frame rotation genuinely moves a vector: `UH076` is NOT the
identity map, so `UH076_norm_sq` / `UH076_inner` are not triviality artefacts. -/
theorem UH076_ne_id :
    UH076 (Real.pi / 2) (lift073 ctrlA076) ≠ lift073 ctrlA076 := by
  intro hcon
  have h0 : UH076 (Real.pi / 2) (lift073 ctrlA076) (slot070 0)
      = lift073 ctrlA076 (slot070 0) := by rw [hcon]
  rw [UH076_slot070, flat076_lift073, lift073_slot070] at h0
  simp only [U065, jv0, jv21, Real.sin_pi_div_two, Real.cos_pi_div_two,
    ctrlA076_zero, ctrlA076_21] at h0
  norm_num at h0

/-- ... while it does preserve that fixture's norm (both sides evaluated). -/
theorem ctrlA076_norm_sq_preserved (φ : ℝ) :
    ‖UH076 φ (lift073 ctrlA076)‖ ^ 2 = 4900 := by
  rw [UH076_norm_sq, lift073_norm_sq]
  simp only [ctrlA076]
  norm_num [Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero]

end KWLaneA076

#print axioms KWLaneA076.UH076_norm_sq
#print axioms KWLaneA076.UH076_inner
#print axioms KWLaneA076.UH076_add
#print axioms KWLaneA076.UH076_smul
#print axioms KWLaneA076.pair_phase076
#print axioms KWLaneA076.UH076_ne_id
