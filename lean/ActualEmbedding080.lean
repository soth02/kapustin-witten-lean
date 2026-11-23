/-
Packet 080 lane C: the ACTUAL `SliceCore` embedding of an arbitrary scalar cutoff.

Given ANY real scalar `β : SpatialPoint → ℝ` we build the actual two-field core object
`mk080 β c : SliceCorrection` whose only nonzero coefficient is field 0 / component 1 /
Lie 0 -- the slot `KWActual070.slot070 3` -- with value `β z * z c`, the second field being
identically zero.

Everything here is CONDITIONAL on explicit hypotheses about `β` (smoothness, vanishing
off a closed ball, a height floor on its support).  No `SliceCore` conclusion is assumed,
no new core predicate is introduced, and the support clause is the real topological one
(`tsupport = closure (Function.support …) ⊆ spatialH`), not a pointwise substitute.
-/
import ActualTraceData070

set_option autoImplicit false

noncomputable section

namespace KWEmbed080

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports
open KWStaticKWAlgebra
open scoped ContDiff

/-! ## 1. The frozen field constructor -/

/-- The frozen field constructor: `β z * z c` in field 0, component 1, Lie 0
(the slot `KWActual070.slot070 3`); every other coefficient, and the whole second
field, is zero. -/
noncomputable def mk080 (β : SpatialPoint → ℝ) (c : Fin 3) : SliceCorrection :=
  (fun z i k => if (i : ℕ) = 1 ∧ (k : ℕ) = 0 then β z * z c else 0, fun _ _ _ => 0)

theorem mk080_fst_apply (β : SpatialPoint → ℝ) (c : Fin 3) (z : SpatialPoint)
    (i : Fin 4) (k : Fin 3) :
    (mk080 β c).1 z i k = if (i : ℕ) = 1 ∧ (k : ℕ) = 0 then β z * z c else 0 := rfl

theorem mk080_snd_apply (β : SpatialPoint → ℝ) (c : Fin 3) (z : SpatialPoint)
    (i : Fin 4) (k : Fin 3) : (mk080 β c).2 z i k = 0 := rfl

/-- Where the cutoff vanishes, the whole actual slice value vanishes. -/
theorem sliceValue_mk080_eq_zero (β : SpatialPoint → ℝ) (c : Fin 3) (z : SpatialPoint)
    (hz : β z = 0) : sliceValue (mk080 β c) z = 0 := by
  have h1 : (mk080 β c).1 z = (0 : Fields) := by
    funext i k
    rw [mk080_fst_apply]
    simp only [Pi.zero_apply]
    split_ifs with h
    · rw [hz, zero_mul]
    · rfl
  have h2 : (mk080 β c).2 z = (0 : Fields) := by
    funext i k
    rw [mk080_snd_apply]
    simp only [Pi.zero_apply]
  show ((mk080 β c).1 z, (mk080 β c).2 z) = 0
  rw [h1, h2]
  rfl

/-! ## 2. The three actual `SliceCore` clauses -/

theorem contDiff_mk080 (β : SpatialPoint → ℝ) (c : Fin 3)
    (hβ : ContDiff ℝ (∞ : WithTop ℕ∞) β) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (sliceValue (mk080 β c)) := by
  have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => (mk080 β c).1 z) := by
    refine contDiff_pi.mpr (fun i => contDiff_pi.mpr (fun k => ?_))
    by_cases h : (i : ℕ) = 1 ∧ (k : ℕ) = 0
    · have he : (fun z : SpatialPoint => (mk080 β c).1 z i k)
          = fun z : SpatialPoint => β z * z c := by
        funext z
        rw [mk080_fst_apply, if_pos h]
      rw [he]
      exact hβ.mul (contDiff_apply ℝ ℝ c)
    · have he : (fun z : SpatialPoint => (mk080 β c).1 z i k)
          = fun _ : SpatialPoint => (0 : ℝ) := by
        funext z
        rw [mk080_fst_apply, if_neg h]
      rw [he]
      exact contDiff_const
  have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => (mk080 β c).2 z) := by
    have he : (fun z : SpatialPoint => (mk080 β c).2 z)
        = fun _ : SpatialPoint => (0 : Fields) := by
      funext z i k
      rw [mk080_snd_apply]
      rfl
    rw [he]
    exact contDiff_const
  exact h1.prodMk h2

theorem hasCompactSupport_mk080 (β : SpatialPoint → ℝ) (c : Fin 3)
    (hzero : ∀ z : SpatialPoint, z ∉ Metric.closedBall (0 : SpatialPoint) 2 → β z = 0) :
    HasCompactSupport (sliceValue (mk080 β c)) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : SpatialPoint) 2)
    (fun z hz => sliceValue_mk080_eq_zero β c z (hzero z hz))

/-- The REAL topological support clause: the closure of the support sits inside the open
upper half space, because the support sits inside the CLOSED height slab `1/4 ≤ z 2`. -/
theorem tsupport_mk080 (β : SpatialPoint → ℝ) (c : Fin 3)
    (hheight : ∀ z : SpatialPoint, β z ≠ 0 → 1/4 ≤ z 2) :
    tsupport (sliceValue (mk080 β c)) ⊆ spatialH := by
  have hclosed : IsClosed {z : SpatialPoint | (1 : ℝ)/4 ≤ z 2} :=
    isClosed_le continuous_const (continuous_apply 2)
  have hslab : tsupport (sliceValue (mk080 β c)) ⊆ {z : SpatialPoint | (1 : ℝ)/4 ≤ z 2} := by
    refine closure_minimal ?_ hclosed
    intro z hz
    have hβz : β z ≠ 0 := by
      intro h0
      exact hz (sliceValue_mk080_eq_zero β c z h0)
    exact hheight z hβz
  intro z hz
  have hz4 : (1 : ℝ)/4 ≤ z 2 := hslab hz
  show (0 : ℝ) < z 2
  exact lt_of_lt_of_le (by norm_num) hz4

/-- **The actual `KWA3SliceCore.SliceCore` clauses for the embedded cutoff.** -/
theorem sliceCore_mk080 (β : SpatialPoint → ℝ) (c : Fin 3)
    (hβ : ContDiff ℝ (∞ : WithTop ℕ∞) β)
    (hzero : ∀ z : SpatialPoint, z ∉ Metric.closedBall (0 : SpatialPoint) 2 → β z = 0)
    (hheight : ∀ z : SpatialPoint, β z ≠ 0 → 1/4 ≤ z 2) :
    SliceCore (mk080 β c) :=
  ⟨contDiff_mk080 β c hβ, hasCompactSupport_mk080 β c hzero, tsupport_mk080 β c hheight⟩

/-! ## 3. The all-slot coefficient formula -/

/-- **The coefficient formula on every one of the 24 actual slots.** -/
theorem coeff_mk080 (β : SpatialPoint → ℝ) (c : Fin 3) (z : SpatialPoint) (j : Fin 24) :
    sliceCoefficient (mk080 β c) z (KWActual070.slot070 j)
      = if (j : ℕ) = 3 then β z * z c else 0 := by
  fin_cases j <;>
    simp only [KWActual070.slot070, sliceCoefficient, mk080, Fin.val_mk] <;>
    norm_num

/-! ## 4. The complexified trace of the embedded pair -/

/-- **The actual `complexAt070` trace of the embedded pair.** -/
theorem complexAt_mk080 (β : SpatialPoint → ℝ) (z : SpatialPoint) (j : Fin 24) :
    KWActual070.complexAt070 (mk080 β 0) (mk080 β 1) z j
      = if (j : ℕ) = 3 then (β z : ℂ) * (((z 0 : ℝ) : ℂ) + Complex.I * ((z 1 : ℝ) : ℂ))
        else 0 := by
  simp only [KWActual070.complexAt070, coeff_mk080]
  split_ifs with h
  · push_cast
    ring
  · push_cast
    ring

end KWEmbed080

end
