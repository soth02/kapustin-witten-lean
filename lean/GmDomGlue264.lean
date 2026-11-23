import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Group
set_option autoImplicit false
namespace GmDomGlue264
theorem dom_glue264 {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (G g : (ℝ × ℝ) × X → E) (P : Set X) (hP : IsOpen P)
    (hG : ∀ c : ℝ, 0 < c → c < 2 →
      ContinuousOn G
        ({p : ℝ × ℝ | c ≤ p.1 ∧ p.1 ≤ 4 - c ∧ c ≤ p.2 ∧ p.2 ≤ 4 - c} ×ˢ P))
    (hg : ContinuousOn g
      ({p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 4 ∧ 0 < p.2 ∧ p.2 < 4 ∧ p.1 ≠ p.2} ×ˢ
        Set.univ))
    (hGg : ∀ q ∈ ({p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 4 ∧ 0 < p.2 ∧ p.2 < 4 ∧ p.1 ≠ p.2} ×ˢ
        (Set.univ : Set X)), G q = g q) :
    ContinuousOn G
      {q : (ℝ × ℝ) × X | (q.2 ∈ P ∨ q.1.1 ≠ q.1.2) ∧
        0 < q.1.1 ∧ q.1.1 < 4 ∧ 0 < q.1.2 ∧ q.1.2 < 4} := by
  apply continuousOn_of_locally_continuousOn
  intro q hq
  rcases hq with ⟨hor, hy, hy4, hs, hs4⟩
  have cy : Continuous (fun z : (ℝ × ℝ) × X => z.1.1) := continuous_fst.fst
  have cs : Continuous (fun z : (ℝ × ℝ) × X => z.1.2) := continuous_fst.snd
  rcases hor with hp | hne
  · let d := min (min q.1.1 (4 - q.1.1)) (min q.1.2 (4 - q.1.2))
    have hd : 0 < d := lt_min (lt_min hy (by linarith)) (lt_min hs (by linarith))
    have hdy : d ≤ q.1.1 := (min_le_left _ _).trans (min_le_left _ _)
    have hdy4 : d ≤ 4 - q.1.1 := (min_le_left _ _).trans (min_le_right _ _)
    have hds : d ≤ q.1.2 := (min_le_right _ _).trans (min_le_left _ _)
    have hds4 : d ≤ 4 - q.1.2 := (min_le_right _ _).trans (min_le_right _ _)
    let c := min 1 (d / 2)
    have hc : 0 < c := lt_min (by norm_num) (by positivity)
    have hc1 : c ≤ 1 := min_le_left _ _
    have hcd : c < d := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let t : Set ((ℝ × ℝ) × X) := {z | c < z.1.1 ∧ z.1.1 < 4 - c ∧
      c < z.1.2 ∧ z.1.2 < 4 - c ∧ z.2 ∈ P}
    have ht : IsOpen t := (isOpen_lt continuous_const cy).inter
      ((isOpen_lt cy continuous_const).inter ((isOpen_lt continuous_const cs).inter
      ((isOpen_lt cs continuous_const).inter (hP.preimage continuous_snd))))
    refine ⟨t, ht, ?_, ?_⟩
    · exact ⟨by linarith, by linarith, by linarith, by linarith, hp⟩
    · apply (hG c hc (by linarith)).mono
      intro z hz
      exact ⟨⟨hz.2.1.le, hz.2.2.1.le, hz.2.2.2.1.le, hz.2.2.2.2.1.le⟩,
        hz.2.2.2.2.2⟩
  · let t : Set ((ℝ × ℝ) × X) := {z | 0 < z.1.1 ∧ z.1.1 < 4 ∧
      0 < z.1.2 ∧ z.1.2 < 4 ∧ z.1.1 ≠ z.1.2}
    have ht : IsOpen t := (isOpen_lt continuous_const cy).inter
      ((isOpen_lt cy continuous_const).inter ((isOpen_lt continuous_const cs).inter
      ((isOpen_lt cs continuous_const).inter (isOpen_ne_fun cy cs))))
    refine ⟨t, ht, ⟨hy, hy4, hs, hs4, hne⟩, ?_⟩
    have hsub : ∀ z ∈ ({q : (ℝ × ℝ) × X | (q.2 ∈ P ∨ q.1.1 ≠ q.1.2) ∧
        0 < q.1.1 ∧ q.1.1 < 4 ∧ 0 < q.1.2 ∧ q.1.2 < 4} ∩ t),
        z ∈ ({p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 4 ∧ 0 < p.2 ∧ p.2 < 4 ∧
          p.1 ≠ p.2} ×ˢ (Set.univ : Set X)) :=
      fun z hz => ⟨hz.2, Set.mem_univ _⟩
    exact (hg.mono hsub).congr (fun z hz => hGg z (hsub z hz))

end GmDomGlue264
