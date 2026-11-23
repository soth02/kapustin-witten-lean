import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Group
set_option autoImplicit false
namespace GmSepGlue262
theorem sep_glue262 {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (f : (ℝ × ℝ) × X → E)
    (hf : ∀ c h0 : ℝ, 0 < c → c < 2 → 0 < h0 →
      ContinuousOn f
        ({p : ℝ × ℝ | c ≤ p.1 ∧ p.1 ≤ 4 - c ∧ c ≤ p.2 ∧ p.2 ≤ 4 - c ∧
            h0 ≤ |p.1 - p.2|} ×ˢ Set.univ)) :
    ContinuousOn f
      ({p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 4 ∧ 0 < p.2 ∧ p.2 < 4 ∧ p.1 ≠ p.2} ×ˢ
        Set.univ) := by
  apply continuousOn_of_locally_continuousOn
  intro q hq
  rcases hq.1 with ⟨hy, hy4, hs, hs4, hne⟩
  let d := min (min q.1.1 (4 - q.1.1)) (min q.1.2 (4 - q.1.2))
  have hd : 0 < d := lt_min (lt_min hy (by linarith)) (lt_min hs (by linarith))
  have hdy : d ≤ q.1.1 := (min_le_left _ _).trans (min_le_left _ _)
  have hdy4 : d ≤ 4 - q.1.1 := (min_le_left _ _).trans (min_le_right _ _)
  have hds : d ≤ q.1.2 := (min_le_right _ _).trans (min_le_left _ _)
  have hds4 : d ≤ 4 - q.1.2 := (min_le_right _ _).trans (min_le_right _ _)
  let c := min 1 (d / 2)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcd : c < d := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have ha : 0 < |q.1.1 - q.1.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let h := |q.1.1 - q.1.2| / 2
  have hh : 0 < h := by dsimp [h]; positivity
  let t : Set ((ℝ × ℝ) × X) := {z | c < z.1.1 ∧ z.1.1 < 4 - c ∧
    c < z.1.2 ∧ z.1.2 < 4 - c ∧ h < |z.1.1 - z.1.2|}
  have cy : Continuous (fun z : (ℝ × ℝ) × X => z.1.1) := continuous_fst.fst
  have cs : Continuous (fun z : (ℝ × ℝ) × X => z.1.2) := continuous_fst.snd
  have ht : IsOpen t := (isOpen_lt continuous_const cy).inter
    ((isOpen_lt cy continuous_const).inter ((isOpen_lt continuous_const cs).inter
    ((isOpen_lt cs continuous_const).inter (isOpen_lt continuous_const (cy.sub cs).abs))))
  refine ⟨t, ht, ?_, ?_⟩
  · change c < q.1.1 ∧ q.1.1 < 4 - c ∧ c < q.1.2 ∧
      q.1.2 < 4 - c ∧ h < |q.1.1 - q.1.2|
    dsimp [h]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · apply (hf c h hc (by linarith) hh).mono
    intro z hz
    exact ⟨⟨hz.2.1.le, hz.2.2.1.le, hz.2.2.2.1.le,
      hz.2.2.2.2.1.le, hz.2.2.2.2.2.le⟩, Set.mem_univ _⟩
end GmSepGlue262
