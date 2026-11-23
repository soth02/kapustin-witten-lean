import Input1StepACutoff
set_option autoImplicit false
noncomputable section
open Finset Filter Set Input1StepACutoff
open scoped ContDiff Topology
namespace Input1NorthCutoff

def scale (e : ℝ) (k : ℕ) : ℝ := e * (1/4 : ℝ)^k
def layer (e : ℝ) (k : ℕ) (t : ℝ) : ℝ := chi (scale e k) (1-t)
def northCut (e : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (∑ k ∈ range (N+1), layer e k t) / (N+1)

theorem scale_pos {e : ℝ} (he : 0 < e) (k : ℕ) : 0 < scale e k := by
  unfold scale
  positivity

theorem scale_anti {e : ℝ} (he : 0 ≤ e) : Antitone (scale e) := by
  intro k l h
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) he

theorem separated {e : ℝ} (he : 0 < e) {j k : ℕ} (h : j < k) :
    2 * scale e k < scale e j := by
  have hs := scale_anti he.le (show j+1 ≤ k from h)
  have hstep : 4 * scale e (j+1) = scale e j := by simp [scale, pow_succ]; ring
  linarith [scale_pos he (j+1)]

theorem layer_smooth (e : ℝ) (k : ℕ) : ContDiff ℝ ∞ (layer e k) :=
  (chi_smooth _).comp (contDiff_const.sub contDiff_id)

theorem northCut_smooth (e : ℝ) (N : ℕ) : ContDiff ℝ ∞ (northCut e N) :=
  (ContDiff.sum (fun k _ => layer_smooth e k)).div_const _

theorem northCut_bounds (e : ℝ) (N : ℕ) (t : ℝ) :
    0 ≤ northCut e N t ∧ northCut e N t ≤ 1 := by
  have hn : (0:ℝ) < N+1 := by positivity
  refine ⟨div_nonneg (sum_nonneg (fun _ _ => chi_nonneg _ _)) hn.le, (div_le_one hn).mpr ?_⟩
  calc (∑ k ∈ range (N+1), layer e k t) ≤ ∑ _k ∈ range (N+1), (1:ℝ) :=
        sum_le_sum (fun _ _ => chi_le_one _ _)
    _ = _ := by simp

theorem northCut_zero {e t : ℝ} (he : 0 < e) (N : ℕ) (ht : 1-t ≤ scale e N) :
    northCut e N t = 0 := by
  have hz (k : ℕ) (hk : k ∈ range (N+1)) : layer e k t = 0 :=
    chi_zero (scale_pos he k) (ht.trans (scale_anti he.le (Nat.le_of_lt_succ (mem_range.mp hk))))
  simp [northCut, sum_eq_zero hz]

theorem northCut_one {e t : ℝ} (he : 0 < e) (N : ℕ) (ht : 2*e ≤ 1-t) :
    northCut e N t = 1 := by
  have ho (k : ℕ) : layer e k t = 1 := by
    have hk : scale e k ≤ e := by simpa [scale] using scale_anti he.le (Nat.zero_le k)
    exact chi_one (scale_pos he k) (by linarith)
  simp [northCut, ho, show (N:ℝ)+1 ≠ 0 by positivity]

theorem northCut_deriv_zero {e t : ℝ} (he : 0 < e) (N : ℕ) (ht : 1-t < scale e N) :
    deriv (northCut e N) t = 0 := by
  have ev : northCut e N =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [lt_mem_nhds (show 1-scale e N < t by linarith)] with x hx
    exact northCut_zero he N (by linarith)
  simpa using ev.deriv_eq

theorem layer_deriv (e : ℝ) (k : ℕ) (t : ℝ) :
    deriv (layer e k) t = -(deriv (chi (scale e k)) (1-t)) := by
  have h := ((chi_smooth (scale e k)).differentiable (by simp) (1-t)).hasDerivAt.comp t
    ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))
  simpa [layer, Function.comp_def] using h.deriv

theorem northCut_deriv (e : ℝ) (N : ℕ) (t : ℝ) :
    deriv (northCut e N) t = (∑ k ∈ range (N+1), deriv (layer e k) t) / (N+1) := by
  apply HasDerivAt.deriv
  exact (HasDerivAt.sum (fun k _ => ((layer_smooth e k).differentiable (by simp) t).hasDerivAt)).div_const _

theorem layer_deriv_sq_sum {e : ℝ} (he : 0 < e) (N : ℕ) (t : ℝ) :
    (∑ k ∈ range (N+1), deriv (layer e k) t)^2 =
       ∑ k ∈ range (N+1), (deriv (layer e k) t)^2 := by
  classical
  have separated' {j k : ℕ} (hjk : j < k) :
      deriv (layer e j) t = 0 ∨ deriv (layer e k) t = 0 := by
    rw [layer_deriv, layer_deriv]
    by_cases hmem : 1-t ∈ Icc (scale e j) (2*scale e j)
    · right
      have ho : 1-t ∉ Icc (scale e k) (2*scale e k) :=
        fun hk => (not_lt_of_ge (hmem.1.trans hk.2)) (separated he hjk)
      simp [chi_deriv_off (scale_pos he k) ho]
    · left
      simp [chi_deriv_off (scale_pos he j) hmem]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (f := fun k => deriv (layer e k) t ^ 2), add_sq, ih]
    have hc : (∑ k ∈ range (n+1), deriv (layer e k) t) * deriv (layer e (n+1)) t = 0 := by
      rw [sum_mul]
      apply sum_eq_zero
      intro k hk
      exact mul_eq_zero.mpr (separated' (mem_range.mp hk))
    linarith

end Input1NorthCutoff
