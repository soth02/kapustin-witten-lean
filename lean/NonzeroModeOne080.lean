/-
Packet 080 parent: an ACTUAL nonzero charge-one selected-mode witness.

The three suppliers are
  * `KWCut080`   (lane A): the explicit smooth rotation-invariant compact cutoff `beta080`;
  * `KWSlot080`  (lane B): the literal accepted `KWPole066.Xi066` action on the slot-3 vector
                           and the scalar rotation identity for `x + I y`;
  * `KWEmbed080` (lane C): the actual `KWA3SliceCore.SliceCore` embedding of an arbitrary
                           cutoff and the all-slot `complexAt070` formula.
No supplier hypothesis survives in the final theorem: lane C's three conditional premises are
discharged by lane A, and lane B's identity is applied to the actual coefficient vector.
-/
import InvariantCutoff080
import FixedSlot080
import ActualEmbedding080

set_option autoImplicit false

noncomputable section

namespace KWNonzero080

open KWA3StaticSlices KWA3SliceCore KWActual070

/-- The real part field of the witness: `beta080 z * z 0` in field 0 / component 1 / Lie 0. -/
def wR080 : SliceCorrection := KWEmbed080.mk080 KWCut080.beta080 0

/-- The imaginary part field of the witness: `beta080 z * z 1` in the same actual slot. -/
def wI080 : SliceCorrection := KWEmbed080.mk080 KWCut080.beta080 1

theorem sliceCore_wR080 : SliceCore wR080 :=
  KWEmbed080.sliceCore_mk080 KWCut080.beta080 0 KWCut080.contDiff_beta080
    KWCut080.beta080_eq_zero_of_far KWCut080.beta080_height

theorem sliceCore_wI080 : SliceCore wI080 :=
  KWEmbed080.sliceCore_mk080 KWCut080.beta080 1 KWCut080.contDiff_beta080
    KWCut080.beta080_eq_zero_of_far KWCut080.beta080_height

/-- The complexified actual trace of the witness at one spatial point is exactly the
slot-3 vector with the complex coefficient `beta080 z * (z 0 + I * z 1)`. -/
theorem complexAt_wR_wI080 (z : SpatialPoint) :
    complexAt070 wR080 wI080 z
      = KWSlot080.e3080 ((KWCut080.beta080 z : ℂ) * (((z 0 : ℝ) : ℂ) + Complex.I * ((z 1 : ℝ) : ℂ))) := by
  funext j
  rw [wR080, wI080, KWEmbed080.complexAt_mk080]
  have h3 : ((3 : Fin 24) : ℕ) = 3 := rfl
  by_cases hj : j = (3 : Fin 24)
  · subst hj
    rw [KWSlot080.e3080_three, if_pos h3]
  · rw [KWSlot080.e3080_of_ne _ hj, if_neg (fun h => hj (Fin.ext (h.trans h3.symm)))]

/-- Sampling at radius one is evaluation at the point itself. -/
theorem X070_one080 (m : SpatialPoint) :
    X070 wR080 wI080 (1 : ℝ) m = complexAt070 wR080 wI080 m := by
  have h : (fun i => (1 : ℝ) * m i) = m := by funext i; ring
  rw [X070, h]

/-- **The literal all-angle selected-mode law** for the witness, at every upper unit-sphere
point including the pole, with the actual positive `Xi066`. -/
theorem modeOne_wR_wI080 : ModeOneTrace070 wR080 wI080 (1 : ℝ) := by
  intro n _hn _hpos φ
  rw [X070_one080, X070_one080, complexAt_wR_wI080, complexAt_wR_wI080,
    KWSlot080.Xi066_e3080]
  rw [KWCut080.beta080_invariant φ n, KWSlot080.rotCoord080 φ n]
  ring_nf

/-- The meridian point of height `3/5` at radius one is the actual unit vector `(4/5, 0, 3/5)`. -/
theorem meridian_three_fifths080 :
    (fun i : Fin 3 => (1 : ℝ) * meridian070 (3 / 5) i) = ![4 / 5, 0, 3 / 5] := by
  have hs : KWCompact061.sCurve061 (3 / 5) = 4 / 5 := by
    have h : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
    rw [KWCompact061.sCurve061, h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  funext i
  fin_cases i <;> simp [meridian070, hs]

/-- The nonzero sampled coefficient: slot 3 of the meridian profile at height `3/5`. -/
theorem traceProfile_value080 :
    traceProfile070 wR080 wI080 (1 : ℝ) (3 / 5) (3 : Fin 24) = (4 / 5 : ℂ) := by
  rw [traceProfile070, X070_one080]
  have hm : (fun i : Fin 3 => (1 : ℝ) * meridian070 (3 / 5) i) = ![4 / 5, 0, 3 / 5] :=
    meridian_three_fifths080
  have h2 : complexAt070 wR080 wI080 (meridian070 (3 / 5)) (3 : Fin 24)
      = complexAt070 wR080 wI080 ![4 / 5, 0, 3 / 5] (3 : Fin 24) := by
    have h1 : meridian070 (3 / 5) = ![4 / 5, 0, 3 / 5] := by
      rw [← hm]; funext i; ring
    rw [h1]
  rw [h2, complexAt_wR_wI080, KWSlot080.e3080_three, KWCut080.beta080_sample]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

/-- **Packet 080 primary target.**  There is an ACTUAL smooth, compactly supported pair of
core slice corrections, supported strictly above the equator, whose complexified 24-slot
angular trace at radius one obeys the literal positive charge-one rotation law at every
upper unit-sphere point, and whose sampled slot-3 coefficient at height `3/5` is `4/5`.
In particular the selected-mode hypothesis is inhabited by a nonzero field. -/
theorem nonzero_mode_one_witness080 :
    ∃ vR vI : KWA3StaticSlices.SliceCorrection,
      KWA3SliceCore.SliceCore vR ∧ KWA3SliceCore.SliceCore vI ∧
      KWActual070.ModeOneTrace070 vR vI (1 : ℝ) ∧
      KWActual070.traceProfile070 vR vI (1 : ℝ) (3 / 5) (3 : Fin 24)
        = (4 / 5 : ℂ) :=
  ⟨wR080, wI080, sliceCore_wR080, sliceCore_wI080, modeOne_wR_wI080, traceProfile_value080⟩

end KWNonzero080
