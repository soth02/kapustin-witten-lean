import Input3RemoteHorizontalWindow
import Input3RemoteVerticalWindow
open Set Filter GmOffDiagOverlap159 Input3SeparatedKernel Input3ContinuousWindow
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor
theorem window_rate : Tendsto (fun T : ℕ => (T:ℝ)⁻¹^3) atTop (𝓝 0) := by
  have h : Tendsto (fun T : ℕ => (T:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using h.pow 3

theorem jump_window {H : ℝ} (hH : 0<H) (a : ℝ) (ha : 0<a) :
    ∀ᶠ T : ℕ in atTop, ∀ (j : Fin 3) (x : Fin 3→ℝ), H≤‖dj j x‖ →
    ‖∑ n∈Input3ContinuousWindow.box T, (window T n:ℂ)*((1/216:ℂ)*ephase x n)‖ ≤ a := by
  obtain ⟨C,hC,h⟩ := constant_window hH
  have e : Tendsto (fun T : ℕ => C*(T:ℝ)⁻¹^3) atTop (𝓝 0) := by simpa using window_rate.const_mul C
  filter_upwards [eventually_ge_atTop (32:ℕ),e.eventually_lt_const ha] with T hT hE j x hj
  exact (h hT j x hj).trans hE.le

theorem separated_window {e H : ℝ} (he : 0<e) (hH : 0<H) : ∃ K : ℝ, 0<K ∧ ∀ a : ℝ, 0<a →
    ∀ᶠ T : ℕ in atTop, ∀ (i : Fin 5) {y s : ℝ}, a≤y → y<4 → 0<s → s<4 → ∀ x : Fin 3→ℝ,
    (e≤|y-s| ∨ ∃ j : Fin 3, H≤‖dj j x‖) → ∀ k l,
    ‖∑ n∈Input3ContinuousWindow.box T, (window T n:ℂ)*((1/216:ℂ)*(ephase x n*coeff i y s n k l))‖ ≤ K*y := by
  obtain ⟨A,hA,V⟩ := vertical_window he
  obtain ⟨B,hB,W⟩ := horizontal_window hH
  refine ⟨max A (2*B),hA.trans_le (le_max_left ..),?_⟩
  intro a ha
  filter_upwards [eventually_ge_atTop (32:ℕ),window_rate.eventually_lt_const ha] with T hT hE
  intro i y s hay hy4 hs hs4 x h k l
  have hy := ha.trans_le hay
  rcases h with h|⟨j,h⟩
  · have hm (n : Lattice) : ‖(window T n:ℂ)‖≤1 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (window_mem T n).1] using (window_mem T n).2
    exact (V i hy hy4 hs hs4 h (Input3ContinuousWindow.box T) _ hm x k l).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hy.le)
  · have hh := W hT i hy hy4.le hs hs4.le j x h k l
    exact hh.trans ((by nlinarith only [mul_le_mul_of_nonneg_left (hE.le.trans hay) hB.le] : B*(y+(T:ℝ)⁻¹^3) ≤ 2*B*y).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hy.le))

end Input3RemoteFloor
