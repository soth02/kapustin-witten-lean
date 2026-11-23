/-
Packet 073 -- frozen common interface for the meridian density certification.

This module contains ONLY the shared objects of the three helper lanes:

* `lift073` : the exact inverse of the accepted 070 slot bijection, valued in the
  ACTUAL Hilbert carrier `KWValueCarrier.ValueVec = EuclideanSpace R Slot`
  (`WithLp 2`), never the finite-Pi supremum-norm type;
* `n073 h s` : the actual meridian point `(s, 0, h)` of `E3`;
* `WR073` / `WI073` : the literal physical vectors of the plan's target identity,
  written with the literal accepted 014/035/042 definitions;
* the Hilbert reindexing facts (lane C): norm square and real pairing of lifted
  vectors are the flat 24-slot Euclidean sums.

Nothing here assumes any coefficient identity.
-/
import PositivityInterface043
import PoleRotationData065
import ActualTraceData070

set_option autoImplicit false

namespace KWInterface073

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ### 1. The frozen slot lift -/

/-- The exact inverse of the accepted 070 spatial slot map, into the actual
`WithLp 2` value carrier. -/
noncomputable def lift073 (x : Fin 24 → ℝ) : ValueVec :=
  (WithLp.equiv 2 _).symm (fun s : Slot => x (slotIdx070 s))

@[simp] theorem lift073_apply (x : Fin 24 → ℝ) (s : Slot) :
    lift073 x s = x (slotIdx070 s) := rfl

/-- The defining property required by the plan: `lift073 x (slot070 j) = x j`. -/
@[simp] theorem lift073_slot070 (x : Fin 24 → ℝ) (j : Fin 24) :
    lift073 x (slot070 j) = x j := by
  simp only [lift073_apply, slotIdx070_slot070]

theorem slot070_bijective : Function.Bijective slot070 :=
  Function.bijective_iff_has_inverse.mpr
    ⟨slotIdx070, slotIdx070_slot070, slot070_slotIdx070⟩

/-- Every slot is hit exactly once by `slot070`, so a slot sum is a `Fin 24` sum. -/
theorem sum_slot073 (f : Slot → ℝ) : ∑ s : Slot, f s = ∑ j : Fin 24, f (slot070 j) :=
  (Fintype.sum_bijective slot070 slot070_bijective _ f (fun _ => rfl)).symm

/-- Two lifted vectors agree iff their flat coordinates agree. -/
theorem lift073_ext {x y : Fin 24 → ℝ} (h : ∀ j : Fin 24, x j = y j) :
    lift073 x = lift073 y := by
  funext s
  simp only [lift073_apply, h]

theorem lift073_eq_iff (x : Fin 24 → ℝ) (w : ValueVec) :
    lift073 x = w ↔ ∀ j : Fin 24, x j = w (slot070 j) := by
  constructor
  · intro hw j; rw [← hw, lift073_slot070]
  · intro hj
    funext s
    have := hj (slotIdx070 s)
    rw [slot070_slotIdx070] at this
    simpa [lift073_apply] using this

/-! ### 2. Linearity of the lift (used by every lane) -/

@[simp] theorem lift073_add (x y : Fin 24 → ℝ) :
    lift073 (fun j => x j + y j) = lift073 x + lift073 y := by
  funext s; simp [lift073_apply]

@[simp] theorem lift073_sub (x y : Fin 24 → ℝ) :
    lift073 (fun j => x j - y j) = lift073 x - lift073 y := by
  funext s; simp [lift073_apply]

@[simp] theorem lift073_smul (c : ℝ) (x : Fin 24 → ℝ) :
    lift073 (fun j => c * x j) = c • lift073 x := by
  funext s; simp [lift073_apply]

/-! ### 3. Lane C: the actual Hilbert norm and pairing are the flat sums -/

theorem lift073_norm_sq (x : Fin 24 → ℝ) :
    ‖lift073 x‖ ^ 2 = ∑ j : Fin 24, (x j) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    sum_slot073 (fun s => ‖lift073 x s‖ ^ 2)]
  exact Finset.sum_congr rfl (fun j _ => by
    simp only [lift073_slot070, Real.norm_eq_abs, sq_abs])

theorem lift073_inner (x y : Fin 24 → ℝ) :
    (@inner ℝ _ _ (lift073 x) (lift073 y)) = ∑ j : Fin 24, x j * y j := by
  rw [PiLp.inner_apply, sum_slot073 (fun s => (inner (lift073 x s) (lift073 y s) : ℝ))]
  exact Finset.sum_congr rfl (fun j _ => by
    simp only [lift073_slot070, RCLike.inner_apply, conj_trivial]
    ring)

/-- The signed pairing of the profile file is the actual Hilbert pairing. -/
theorem pair24055_eq_inner (x y : Fin 24 → ℝ) :
    pair24055 x y = (@inner ℝ _ _ (lift073 x) (lift073 y)) := by
  rw [lift073_inner]; rfl

/-! ### 4. The meridian point and the two physical vectors -/

/-- The actual `E3` meridian unit vector `(s, 0, h)`. -/
noncomputable def n073 (h s : ℝ) : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![s, 0, h]

@[simp] theorem n073_zero (h s : ℝ) : n073 h s 0 = s := rfl
@[simp] theorem n073_one (h s : ℝ) : n073 h s 1 = 0 := rfl
@[simp] theorem n073_two (h s : ℝ) : n073 h s 2 = h := rfl

/-- The literal physical first vector of the plan's target. -/
noncomputable def WR073 (h s : ℝ) (u v ud : Fin 24 → ℝ) : ValueVec :=
  formAct (K 0) ((-h * s) • lift073 ud)
    + formAct (K 1) (s⁻¹ • lift073 (fun j => J065 u j - v j))
    + formAct (K 2) ((s ^ 2) • lift073 ud)
    + h⁻¹ • KWSingular035.M (n073 h s) (lift073 u)
    + KWFull042.R042 (n073 h s) (lift073 u)

/-- The literal physical second vector of the plan's target. -/
noncomputable def WI073 (h s : ℝ) (u v vd : Fin 24 → ℝ) : ValueVec :=
  formAct (K 0) ((-h * s) • lift073 vd)
    + formAct (K 1) (s⁻¹ • lift073 (fun j => J065 v j + u j))
    + formAct (K 2) ((s ^ 2) • lift073 vd)
    + h⁻¹ • KWSingular035.M (n073 h s) (lift073 v)
    + KWFull042.R042 (n073 h s) (lift073 v)

/-- The physical meridian density, written with the actual Hilbert norm and the
two signed `gammaFiber` cross terms. -/
noncomputable def meridian073 (h s : ℝ) (u v ud vd : Fin 24 → ℝ) : ℝ :=
  ‖WR073 h s u v ud‖ ^ 2 + ‖WI073 h s u v vd‖ ^ 2
    + (@inner ℝ _ _ (gammaFiber (n073 h s) (WR073 h s u v ud)) (lift073 u))
    + (@inner ℝ _ _ (gammaFiber (n073 h s) (WI073 h s u v vd)) (lift073 v))

end KWInterface073
