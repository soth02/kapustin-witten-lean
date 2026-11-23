import Core170
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Job energy-restriction-cutoff-lean-178: the Euclidean-radius cutoff χ (first test)

χ ρ z = smoothTransition ((b - ‖z‖₂²) / (b - a)), a = (2ρ+1)², b = (2ρ+3/2)²; a smooth function of the
Euclidean ‖z‖² (NOT a sup-norm `ContDiffBump`).  First test: `cutoff_eq_one` on `KsetE ρ` and
`tsupport_cutoff_sub` inside the radius-(2ρ+2) Euclidean ball of `Uset ρ`. -/

set_option autoImplicit false
noncomputable section
namespace KWEnergyCutoff178

open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy KWCSliceJets
open KWRegularityImports KWE3JetCarrier121 KWE3RestrictK147 KWE3RestrictK147Rev KWEnergyRestrict170
open MeasureTheory Set Filter Metric

/-- Euclidean squared radius. -/
noncomputable def sq3 (z : SpatialPoint) : ℝ := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2

theorem sq3_nonneg (z : SpatialPoint) : 0 ≤ sq3 z := by unfold sq3; positivity

theorem continuous_sq3 : Continuous sq3 := by unfold sq3; fun_prop

theorem contDiff_sq3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) sq3 := by
  unfold sq3
  have h : ∀ j : Fin 3, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : SpatialPoint => z j) :=
    fun j => contDiff_apply ℝ ℝ j
  exact (((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)

/-- The round cutoff. -/
def cutoff (ρ : ℝ) (z : SpatialPoint) : ℝ :=
  Real.smoothTransition (((2 * ρ + 3 / 2) ^ 2 - sq3 z) / ((2 * ρ + 3 / 2) ^ 2 - (2 * ρ + 1) ^ 2))

theorem gap_pos (ρ : ℝ) (hρ : 0 ≤ ρ) : 0 < (2 * ρ + 3 / 2) ^ 2 - (2 * ρ + 1) ^ 2 := by nlinarith

theorem cutoff_nonneg (ρ : ℝ) (z : SpatialPoint) : 0 ≤ cutoff ρ z := Real.smoothTransition.nonneg _

theorem cutoff_le_one (ρ : ℝ) (z : SpatialPoint) : cutoff ρ z ≤ 1 := Real.smoothTransition.le_one _

theorem contDiff_cutoff (ρ : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutoff ρ) := by
  unfold cutoff
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_sq3).div_const _)

/-- **First test (a)**: χ = 1 on `KsetE ρ`. -/
theorem cutoff_eq_one (ρ : ℝ) (hρ : 0 ≤ ρ) (z : SpatialPoint) (hz : z ∈ KsetE ρ) : cutoff ρ z = 1 := by
  have hs : sq3 z ≤ (2 * ρ + 1) ^ 2 := by
    have h1 : Real.sqrt (sq3 z) ≤ 2 * ρ + 1 := hz
    have h2 := Real.sq_sqrt (sq3_nonneg z)
    nlinarith [Real.sqrt_nonneg (sq3 z)]
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (gap_pos ρ hρ)]
  linarith

theorem sq3_lt_of_cutoff_ne (ρ : ℝ) (hρ : 0 ≤ ρ) (z : SpatialPoint) (hz : cutoff ρ z ≠ 0) :
    sq3 z < (2 * ρ + 3 / 2) ^ 2 := by
  by_contra h
  apply hz
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (gap_pos ρ hρ).le

theorem tsupport_cutoff_sub_sq (ρ : ℝ) (hρ : 0 ≤ ρ) :
    tsupport (cutoff ρ) ⊆ {z | sq3 z ≤ (2 * ρ + 3 / 2) ^ 2} :=
  closure_minimal (fun z hz => (sq3_lt_of_cutoff_ne ρ hρ z hz).le)
    (isClosed_le continuous_sq3 continuous_const)

/-- **First test (b)**: `tsupport χ` lies in the open Euclidean ball of radius 2ρ+2 (the ball part of `Uset ρ`). -/
theorem tsupport_cutoff_sub (ρ : ℝ) (hρ : 0 ≤ ρ) :
    tsupport (cutoff ρ) ⊆ {z | Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) < 2 * ρ + 2} := by
  intro z hz
  have h := tsupport_cutoff_sub_sq ρ hρ hz
  show Real.sqrt (sq3 z) < 2 * ρ + 2
  calc Real.sqrt (sq3 z) ≤ Real.sqrt ((2 * ρ + 3 / 2) ^ 2) := Real.sqrt_le_sqrt h
    _ = 2 * ρ + 3 / 2 := Real.sqrt_sq (by linarith)
    _ < 2 * ρ + 2 := by linarith

theorem hasCompactSupport_cutoff (ρ : ℝ) (hρ : 0 ≤ ρ) : HasCompactSupport (cutoff ρ) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : SpatialPoint) (2 * ρ + 3 / 2))
    isClosed_closure ?_
  intro z hz
  have h := tsupport_cutoff_sub_sq ρ hρ hz
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
  intro j
  have hj : z j ^ 2 ≤ (2 * ρ + 3 / 2) ^ 2 := by
    have : z j ^ 2 ≤ sq3 z := by
      unfold sq3; fin_cases j <;> simp <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
    exact this.trans h
  rw [Real.norm_eq_abs]
  exact abs_le.2 (abs_le_of_sq_le_sq' hj (by linarith))

/-- A uniform gradient bound `L` for χ (continuity + compact support; no explicit constant needed). -/
theorem cutoff_fderiv_bound (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z, ‖fderiv ℝ (cutoff ρ) z‖ ≤ L := by
  obtain ⟨L, hL⟩ := ((contDiff_cutoff ρ).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.fderiv (𝕜 := ℝ) (hasCompactSupport_cutoff ρ hρ))
  exact ⟨max L 0, le_max_right _ _, fun z => (hL z).trans (le_max_left _ _)⟩

end KWEnergyCutoff178

#print axioms KWEnergyCutoff178.cutoff_eq_one
#print axioms KWEnergyCutoff178.tsupport_cutoff_sub
#print axioms KWEnergyCutoff178.cutoff_fderiv_bound
