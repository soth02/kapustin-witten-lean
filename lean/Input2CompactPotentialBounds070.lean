import Input2PotentialJointContinuity070
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded
set_option autoImplicit false
namespace Input2CompactPotentialBounds070
open KWSeamm280 KWSzaHtail258
open scoped Topology ComplexInnerProductSpace

theorem potential_real_smul (d : KWTargetApproximation.Data) (x : X3)
    (a : ℝ) (z : CValue) :
    KWPairConsumer330.potential d x (a • z) =
      a • KWPairConsumer330.potential d x z := by
  apply ext_inner_right ℂ
  intro w
  rw [KWPairConsumer330.potential_clause,
    inner_smul_left_eq_smul, ← KWPairConsumer330.potential_clause,
    inner_smul_left_eq_smul]

theorem compact_potential_bound (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d)
    (L : Set X3) (hL : IsCompact L)
    (hLpos : L ⊆ {x : X3 | 0 < x 2}) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ x ∈ L, ∀ z : CValue,
        ‖KWPairConsumer330.potential d x z‖ ≤ B * ‖z‖ := by
  let S : Set CValue := Metric.sphere 0 1
  have hS : IsCompact S := isCompact_sphere (0 : CValue) 1
  have hc : ContinuousOn
      (fun p : X3 × CValue => KWPairConsumer330.potential d p.1 p.2)
      (L ×ˢ S) :=
    (Input2PotentialJointContinuity070.potential_continuousOn d hs).mono
      (fun p hp => hLpos hp.1)
  obtain ⟨C, hC⟩ := (hL.prod hS).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx z
  by_cases hz : z = 0
  · subst z
    have h0 : KWPairConsumer330.potential d x 0 = 0 := by
      simpa only [zero_smul] using potential_real_smul d x (0 : ℝ) (0 : CValue)
    simp only [h0, norm_zero, mul_zero, le_refl]
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let u : CValue := (‖z‖⁻¹ : ℝ) • z
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (norm_nonneg z), inv_mul_cancel₀ hn]
    have hus : u ∈ S := by
      change dist u 0 = 1
      simpa only [dist_zero_right] using hu
    have hzu : ‖z‖ • u = z := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    calc
      ‖KWPairConsumer330.potential d x z‖ =
          ‖‖z‖ • KWPairConsumer330.potential d x u‖ := by
        rw [← potential_real_smul, hzu]
      _ = ‖z‖ * ‖KWPairConsumer330.potential d x u‖ := by
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg z)]
      _ ≤ ‖z‖ * max C 0 :=
        mul_le_mul_of_nonneg_left ((hC (x,u) ⟨hx,hus⟩).trans (le_max_left _ _))
          (norm_nonneg z)
      _ = max C 0 * ‖z‖ := mul_comm _ _

end Input2CompactPotentialBounds070
