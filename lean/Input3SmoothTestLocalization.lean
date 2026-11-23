import Input3SmoothTestAdapter
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option autoImplicit false
open Set Filter Input3PeriodicCubeFTC
open scoped Topology ContDiff
namespace Input3SmoothPeriodicTests

/-- Smooth periodic extension of the test near a compact height band,
requiring smoothness and periodicity only on its open height neighborhood. -/
theorem localize (F : Family) {lo a b hi : ℝ} (hla : lo < a) (hab : a ≤ b) (hbh : b < hi)
    (hF : ContDiffOn ℝ ∞ F (Ioo lo hi ×ˢ (univ : Set Space)))
    (hP : ∀ y ∈ Ioo lo hi, Periodic (fun x => F (y,x))) :
    ∃ G : Family, ContDiff ℝ ∞ G ∧ (∀ y, Periodic (fun x => G (y,x))) ∧
      ∀ y ∈ Icc a b, ∀ᶠ z in 𝓝 y, ∀ x, G (z,x) = F (z,x) := by
  let c := (a+b)/2
  let d := (b-a)/2
  let e := min (a-lo) (hi-b) / 3
  have he : 0 < e := div_pos (lt_min (sub_pos.mpr hla) (sub_pos.mpr hbh)) (by norm_num)
  have he₁ : 3*e ≤ a-lo := by dsimp [e]; linarith [min_le_left (a-lo) (hi-b)]
  have he₂ : 3*e ≤ hi-b := by dsimp [e]; linarith [min_le_right (a-lo) (hi-b)]
  let χ : ContDiffBump c := ⟨d+e,d+2*e, by dsimp [d]; linarith, by linarith⟩
  have hout : Metric.closedBall c χ.rOut ⊆ Ioo lo hi := by
    intro z hz
    rw [Real.closedBall_eq_Icc] at hz
    change c-(d+2*e) ≤ z ∧ z ≤ c+(d+2*e) at hz
    dsimp [c,d] at hz; constructor <;> linarith [hz.1,hz.2]
  have hin : Icc a b ⊆ Metric.ball c χ.rIn := by
    intro z hz
    rw [Real.ball_eq_Ioo]
    change c-(d+e)<z ∧ z<c+(d+e)
    dsimp [c,d]; constructor <;> linarith [hz.1,hz.2]
  let G (p : ℝ × Space) := (χ p.1 : ℂ) * F p
  have hχ : ContDiff ℝ ∞ (fun p : ℝ × Space => (χ p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp contDiff_fst)
  refine ⟨G, contDiff_iff_contDiffAt.mpr (fun p => ?_), fun y x j => ?_,fun y hy => ?_⟩
  · by_cases h : p.1 ∈ Ioo lo hi
    · exact hχ.contDiffAt.mul (hF.contDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨h,mem_univ _⟩))
    · have hp : p.1 ∈ (Metric.closedBall c χ.rOut)ᶜ := fun hm => h (hout hm)
      have heq : G =ᶠ[𝓝 p] (fun _ => 0) := by
        filter_upwards [continuous_fst.continuousAt (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hp)] with z hz
        have hz' : χ.rOut ≤ dist z.1 c := le_of_not_ge hz
        simp [G,χ.zero_of_le_dist hz']
      exact contDiffAt_const.congr_of_eventuallyEq heq
  · by_cases h : y ∈ Ioo lo hi
    · exact congrArg (fun z : ℂ => (χ y : ℂ) * z) (hP y h x j)
    · have hz : χ.rOut ≤ dist y c := le_of_not_ge (fun hdist => h (hout hdist))
      simp [G,χ.zero_of_le_dist hz]
  · filter_upwards [χ.eventuallyEq_one_of_mem_ball (hin hy)] with z hz
    intro x
    change χ z = 1 at hz
    simp [G,hz]

/-- Local input produces profiles that equal the literal coefficients, also
to first order at both endpoints. The global smooth extension supplies the
globally-defined profiles required by the original Test structure. -/
theorem local_test (F : Family) {lo a b hi : ℝ} (hla : lo < a) (hab : a ≤ b) (hbh : b < hi)
    (hF : ContDiffOn ℝ ∞ F (Ioo lo hi ×ˢ (univ : Set Space)))
    (hP : ∀ y ∈ Ioo lo hi, Periodic (fun x => F (y,x)))
    (ha : ∀ x, F (a,x) = 0) (hb : ∀ x, F (b,x) = 0) :
    ∃ (φ : Lattice → ℝ → ℂ) (A : Lattice → ℝ), Input3InfiniteGreen.Test a b φ A ∧
      ∀ n y, y ∈ Icc a b → φ n =ᶠ[𝓝 y] (fun z => coefficient (fun x => F (z,x)) n) := by
  obtain ⟨G,hG,hPG,he⟩ := localize F hla hab hbh hF hP
  obtain ⟨A,hA⟩ := test G hG hPG a b
    (fun x => ((he a ⟨le_rfl,hab⟩).self_of_nhds x).trans (ha x))
    (fun x => ((he b ⟨hab,le_rfl⟩).self_of_nhds x).trans (hb x))
  refine ⟨_,A,hA,fun n y hy => ?_⟩
  filter_upwards [he y hy] with z hz
  exact congrArg (fun g => coefficient g n) (funext hz)

end Input3SmoothPeriodicTests
