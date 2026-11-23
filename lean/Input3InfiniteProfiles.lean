import Input3InfiniteHorizontal
open MeasureTheory Set Filter
open scoped Topology Interval
open Input3SeparatedKernel
noncomputable section
namespace Input3InfiniteGreen

noncomputable def weight (n : Lattice) : ℝ := 1 + ∑ j : Fin 3, |(n j : ℝ)|

theorem one_le_weight (n : Lattice) : 1 ≤ weight n := by
  unfold weight
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

structure Test (a b : ℝ) (φ : Lattice → ℝ → ℂ) (A : Lattice → ℝ) : Prop where
  smooth : ∀ n, ContDiff ℝ 1 (φ n)
  left : ∀ n, φ n a = 0
  right : ∀ n, φ n b = 0
  nonneg : ∀ n, 0 ≤ A n
  summable : Summable fun n => weight n * A n
  bound : ∀ n y, y ∈ Icc a b → ‖φ n y‖ + ‖deriv (φ n) y‖ ≤ A n

theorem Test.summable_A {a b : ℝ} {φ : Lattice → ℝ → ℂ} {A : Lattice → ℝ} (T : Test a b φ A) :
    Summable A := by
  apply Summable.of_nonneg_of_le T.nonneg _ T.summable
  exact fun n => le_mul_of_one_le_left (T.nonneg n) (one_le_weight n)

theorem Test.profile_summable {a b : ℝ} {φ : Lattice → ℝ → ℂ} {A : Lattice → ℝ} (T : Test a b φ A)
    {y : ℝ} (hy : y ∈ Icc a b) : (Summable fun n => ‖φ n y‖) ∧ (Summable fun n => ‖deriv (φ n) y‖) := by
  constructor
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (T.bound n y hy)) T.summable_A
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (T.bound n y hy)) T.summable_A

theorem Test.height_derivative {a b : ℝ} {φ : Lattice → ℝ → ℂ} {A : Lattice → ℝ} (T : Test a b φ A)
    {y : ℝ} (hy : y ∈ Ioo a b) (r : Tangent) :
    HasDerivAt (fun t => horizontal (fun n => φ n t) r)
      (horizontal (fun n => deriv (φ n) y) r) y := by
  unfold horizontal
  apply hasDerivAt_tsum_of_isPreconnected (g := fun n t => φ n t * character n r)
      (g' := fun n t => deriv (φ n) t * character n r) (y := y) (u := A) (t := Ioo a b) (y₀ := y) T.summable_A
      isOpen_Ioo isPreconnected_Ioo
  · exact fun n t _ => ((T.smooth n).differentiable (by norm_num) t).hasDerivAt.mul_const _
  · intro n t ht
    rw [norm_mul, character_norm, mul_one]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (T.bound n t (mem_Icc_of_Ioo ht))
  · exact hy
  · exact (horizontal_hasSum (T.profile_summable (mem_Icc_of_Ioo hy)).1 r).summable
  · exact hy

/-- A common summable height majorant gives integrability of the actual series limit
    as well as exchange of the lattice series and the height integral. -/
theorem height_exchange {a b : ℝ} (hab : a ≤ b) (f : Lattice → ℝ → ℂ) (F : ℝ → ℂ) (U : Lattice → ℝ)
    (hf : ∀ n, IntervalIntegrable (f n) volume a b)
    (hU : Summable U) (hdom : ∀ᵐ y ∂volume.restrict (Ι a b), ∀ n, ‖f n y‖ ≤ U n)
    (hlim : ∀ᵐ y ∂volume.restrict (Ι a b), HasSum (fun n => f n y) (F y)) :
    IntervalIntegrable F volume a b ∧ HasSum (fun n => ∫ y in a..b, f n y) (∫ y in a..b, F y) := by
  let μ := volume.restrict (Ι a b)
  have hfi (n : Lattice) : Integrable (f n) μ := intervalIntegrable_iff.mp (hf n)
  have hFm : AEStronglyMeasurable F μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun s : Finset Lattice => Finset.aestronglyMeasurable_sum s fun n _ => (hfi n).aestronglyMeasurable)
      hlim
  have hc : Integrable (fun _ : ℝ => ∑' n, U n) μ := intervalIntegrable_iff.mp (by
    exact intervalIntegrable_const)
  have hb : ∀ᵐ y ∂μ, ‖F y‖ ≤ ∑' n, U n := by
    filter_upwards [hdom, hlim] with y hy hl
    rw [← hl.tsum_eq]
    have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg (f n y)) hy hU
    exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hy hU)
  have hs := MeasureTheory.hasSum_integral_of_dominated_convergence (μ := μ) (F := f)
    (f := F) (fun n _ => U n) (fun n => (hfi n).aestronglyMeasurable)
    (fun n => hdom.mono (fun _ h => h n)) (Eventually.of_forall (fun _ => hU)) hc hlim
  refine ⟨intervalIntegrable_iff.mpr (hc.mono' hFm hb), ?_⟩
  simpa only [μ, uIoc_of_le hab, intervalIntegral.integral_of_le hab] using hs

end Input3InfiniteGreen
