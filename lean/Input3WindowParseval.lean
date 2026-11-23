import Input3FiniteWindow

open MeasureTheory Set Filter CubeOrthogonality1160 Input3AllPeriodSeparation
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3ContinuousWindow

theorem parseval (f : Space→ℂ) (hc : Continuous f) (hp : ∀ x j, f (x+Pi.single j 6)=f x) :
    HasSum (fun n : Label => ‖coefficient 3 f (-n)‖^2) ((1/216:ℝ)*∫ x in Q 3, ‖f x‖^2) := by
  have h := Input3CubeTorus.cube_parseval f hc hp
  have he (n : Label) : Input3SmoothPeriodicTests.coefficient f n=coefficient 3 f n := by
    unfold Input3SmoothPeriodicTests.coefficient coefficient
    norm_num
  exact ((Equiv.neg Label).hasSum_iff (f:=fun n => ‖coefficient 3 f n‖^2)).2 (by simpa only [he] using h)

private theorem sum_limit {v : ℕ→Label→ℝ} {d : Label→ℝ} (hd : Summable d)
    (hp : ∀ n, Tendsto (fun t => v t n) atTop (𝓝 0)) (hb : ∀ t n, ‖v t n‖≤d n) :
    Tendsto (fun t => ∑' n, v t n) atTop (𝓝 0) := by
  have hi : Integrable d Measure.count := integrable_count_iff.mpr (by
    simpa only [Real.norm_eq_abs,abs_of_nonneg ((norm_nonneg _).trans (hb 0 _))] using hd)
  have hik (t : ℕ) : Integrable (v t) Measure.count :=
    integrable_count_iff.mpr (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb t) hd)
  have H := tendsto_integral_of_dominated_convergence (μ:=Measure.count) d
    (fun t => (hik t).aestronglyMeasurable) hi (fun t => Eventually.of_forall (hb t)) (Eventually.of_forall hp)
  have eq (t : ℕ) : (∫ n, v t n ∂Measure.count)=∑' n, v t n := by
    rw [integral_countable' (hik t)]
    simp [Measure.real]
  simpa only [eq,integral_zero] using H

theorem square_error (f : Space→ℂ) (hc : Continuous f) (hp : ∀ x j, f (x+Pi.single j 6)=f x)
    (S : ℕ→Finset Label) (m : ℕ→Label→ℂ) (hb : ∀ t n, ‖m t n‖≤1)
    (hs : ∀ n, Tendsto (fun t => if n∈S t then m t n else 0) atTop (𝓝 1)) :
    Tendsto (fun t => ∫ x in Q 3, ‖regularized 3 (S t) (m t) f x-f x‖^2) atTop (𝓝 0) := by
  classical
  let a := fun n : Label => coefficient 3 f (-n)
  let w := fun t n => if n∈S t then m t n else 0
  let b := fun t n => ‖(w t n-1)*a n‖^2
  have hsum := (parseval f hc hp).summable.mul_left 4
  have he (t : ℕ) := parseval (fun x => regularized 3 (S t) (m t) f x-f x) ((waveSum_cont 3 (S t) _).sub hc)
    (fun x j => by simp only [regularized,waveSum_per,hp])
  have hl : Tendsto (fun t => ∑' n, b t n) atTop (𝓝 0) := by
    apply sum_limit hsum
    · intro n
      have H := ((((hs n).sub_const 1).mul_const (a n)).norm.pow 2)
      simpa [b,w] using H
    · intro t n
      have hn : ‖w t n‖≤1 := by dsimp [w];split_ifs <;> simp [hb]
      have h2 : ‖w t n-1‖≤2 := (norm_sub_le _ _).trans (by rw [norm_one];linarith)
      rw [Real.norm_of_nonneg (sq_nonneg (‖(w t n-1)*a n‖))]
      simp only [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by norm_num)) (sq_nonneg _)
  have h (t : ℕ) : ∑' n, b t n = (1/216:ℝ)*(∫ x in Q 3, ‖regularized 3 (S t) (m t) f x-f x‖^2) := by
    have H := (he t).tsum_eq
    change (∑' n, ‖coefficient 3 (fun x => regularized 3 (S t) (m t) f x-f x) (-n)‖^2)=_ at H
    simpa only [error_coefficient _ _ f hc,b,w,a] using H
  have H := hl.const_mul 216
  simpa only [h,←mul_assoc,show (216:ℝ)*(1/216)=1 by norm_num,one_mul,mul_zero] using H

end Input3ContinuousWindow