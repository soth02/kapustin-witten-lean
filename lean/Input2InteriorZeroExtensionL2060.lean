import Input2CompactPotentialBounds070
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option autoImplicit false
open MeasureTheory
namespace Input2InteriorZeroExtensionL2060
open KWSeamm280 KWSzaHtail258

theorem omega_open : IsOpen {x : X3 | 0 < x 2} :=
  isOpen_lt continuous_const (continuous_apply 2)

theorem zero_extend_memLp (g : Carrier muX) :
    MemLp ({x : X3 | 0 < x 2}.indicator (g : X3 → CValue)) 2
      (volume : Measure X3) := by
  apply (memLp_indicator_iff_restrict omega_open.measurableSet).mpr
  exact Lp.memLp g

theorem potential_zero (d : KWTargetApproximation.Data) (x : X3) :
    KWPairConsumer330.potential d x 0 = 0 := by
  simpa only [zero_smul] using
    Input2CompactPotentialBounds070.potential_real_smul d x (0 : ℝ) (0 : CValue)

theorem zero_extended_potential_stronglyMeasurable (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (g : Carrier muX) :
    StronglyMeasurable ({x : X3 | 0 < x 2}.indicator
      (fun x => KWPairConsumer330.potential d x ((g : X3 → CValue) x))) := by
  classical
  letI : MeasurableSpace CValue := borel CValue
  letI : BorelSpace CValue := ⟨rfl⟩
  have hO : MeasurableSet {p : X3 × CValue | 0 < p.1 2} :=
    (isOpen_lt continuous_const ((continuous_apply 2).comp continuous_fst)).measurableSet
  have hm := (Input2PotentialJointContinuity070.potential_continuousOn d hs).measurable_piecewise
    (continuous_const.continuousOn :
      ContinuousOn (fun _ : X3 × CValue => (0 : CValue))
        {p : X3 × CValue | 0 < p.1 2}ᶜ) hO
  have hg : Measurable (fun x : X3 => (x, (g : X3 → CValue) x)) :=
    measurable_id.prodMk (Lp.stronglyMeasurable g).measurable
  have heq : (fun x : X3 =>
      {p : X3 × CValue | 0 < p.1 2}.piecewise
        (fun p => KWPairConsumer330.potential d p.1 p.2) (fun _ => 0)
        (x, (g : X3 → CValue) x)) =
      {x : X3 | 0 < x 2}.indicator
        (fun x => KWPairConsumer330.potential d x ((g : X3 → CValue) x)) := by
    funext x
    by_cases hx : 0 < x 2 <;> simp [Set.piecewise, Set.indicator, hx]
  have hcomp : Measurable (fun x : X3 =>
      {p : X3 × CValue | 0 < p.1 2}.piecewise
        (fun p => KWPairConsumer330.potential d p.1 p.2) (fun _ => 0)
        (x, (g : X3 → CValue) x)) := hm.comp hg
  rw [heq] at hcomp
  exact hcomp.stronglyMeasurable

theorem zero_extended_potential_memLp (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (g : Carrier muX)
    (K : Set X3) (hK : IsCompact K)
    (hKpos : K ⊆ {x : X3 | 0 < x 2})
    (hg : ∀ᵐ x ∂muX, x ∉ K → (g : X3 → CValue) x = 0) :
    MemLp ({x : X3 | 0 < x 2}.indicator
      (fun x => KWPairConsumer330.potential d x ((g : X3 → CValue) x)))
      2 (volume : Measure X3) := by
  obtain ⟨B, _, hB⟩ :=
    Input2CompactPotentialBounds070.compact_potential_bound d hs K hK hKpos
  have hgv : ∀ᵐ x ∂(volume : Measure X3),
      x ∈ {x : X3 | 0 < x 2} → (x ∉ K → (g : X3 → CValue) x = 0) :=
    (ae_restrict_iff' omega_open.measurableSet).mp hg
  apply (zero_extend_memLp g).of_le_mul
    (zero_extended_potential_stronglyMeasurable d hs g).aestronglyMeasurable
  filter_upwards [hgv] with x hx
  by_cases hO : x ∈ {x : X3 | 0 < x 2}
  · simp only [Set.indicator_of_mem hO]
    by_cases hxK : x ∈ K
    · exact hB x hxK _
    · rw [hx hO hxK, potential_zero]
      simp
  · simp only [Set.indicator_of_not_mem hO, norm_zero, mul_zero, le_refl]

end Input2InteriorZeroExtensionL2060
