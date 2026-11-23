import Residual512
set_option autoImplicit false
noncomputable section
namespace KWMollify512
open KWCoordinateLaplacian KWRLap453 KWEJoin467
open scoped ContDiff

theorem second_eval_error (v w : Point → ℝ) (x e : Point) (eta : ℝ)
    (he : ‖e‖ = 1)
    (hh : ‖iteratedFDeriv ℝ 2 w x - iteratedFDeriv ℝ 2 v x‖ ≤ eta) :
    |fderiv ℝ (fderiv ℝ w) x e e - fderiv ℝ (fderiv ℝ v) x e e| ≤ eta := by
  have h := (iteratedFDeriv ℝ 2 w x - iteratedFDeriv ℝ 2 v x).le_opNorm (fun _ => e)
  have h' : |fderiv ℝ (fderiv ℝ w) x e e - fderiv ℝ (fderiv ℝ v) x e e| ≤
      ‖iteratedFDeriv ℝ 2 w x - iteratedFDeriv ℝ 2 v x‖ := by
    simpa [ContinuousMultilinearMap.sub_apply, iteratedFDeriv_two_apply, he] using h
  exact h'.trans hh

theorem lap_error (v w : Point → ℝ) (x : Point) (eta : ℝ)
    (hh : ‖iteratedFDeriv ℝ 2 w x - iteratedFDeriv ℝ 2 v x‖ ≤ eta) :
    |classicalLap w x-classicalLap v x| ≤ 3*eta := by
  have h1 := second_eval_error v w x (1,0,0) eta (by simp) hh
  have h2 := second_eval_error v w x (0,1,0) eta (by simp) hh
  have h3 := second_eval_error v w x (0,0,1) eta (by simp) hh
  rw [abs_le] at h1 h2 h3 ⊢
  unfold classicalLap
  constructor <;> linarith

theorem residual_transfer (v w : Point → ℝ) (K : Set Point) (eta B Qmax : ℝ)
    (he : 0 < eta) (he1 : eta ≤ 1)
    (hq : ∀ x ∈ K, |coefficient x| ≤ Qmax)
    (hv : ∀ x ∈ K, |v x| ≤ B-1)
    (hw : ∀ x ∈ K, |w x-v x| ≤ eta)
    (hh : ∀ x ∈ K, ‖iteratedFDeriv ℝ 2 w x-iteratedFDeriv ℝ 2 v x‖ ≤ eta) :
    ∀ x ∈ K, |KWEJoin467.residual w x-KWEJoin467.residual v x| ≤
      (3+2*Qmax*Real.exp (2*B))*eta := by
  intro x hx
  exact residual_transfer_of_lap v w x eta B Qmax he.le he1 (hq x hx) (hv x hx)
    (hw x hx) (lap_error v w x eta (hh x hx))

noncomputable def quadratic (p : Point) : ℝ := p.1^2+p.2.1^2+p.2.2^2

theorem quadratic_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) quadratic := by
  exact ((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).add
    ((contDiff_snd.comp contDiff_snd).pow 2)

theorem quadratic_value : quadratic (1,2,3) = 14 := by norm_num [quadratic]

theorem quadratic_witness (eta : ℝ) (he : 0 < eta) :
    ∃ w : Point → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) w ∧
      ∀ x ∈ Metric.closedBall (0 : Point) 1, ∀ j : ℕ, j ≤ 2 →
        ‖iteratedFDeriv ℝ j w x - iteratedFDeriv ℝ j quadratic x‖ ≤ eta :=
  smooth_self_approximation quadratic quadratic_smooth (Metric.closedBall 0 1) eta he

theorem exp_bound_value : |Real.exp (-2*(0:ℝ))-Real.exp (-2*0)| ≤
    2*Real.exp (2*1)*(1/2) :=
  exp_error 0 0 1 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end KWMollify512
