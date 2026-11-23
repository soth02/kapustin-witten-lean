import Input3ChartActionBounds

open Set KWTargetPerturbation Input3PhysicalKernel
set_option autoImplicit false
noncomputable section
namespace Input3Shell

theorem small_radius (p q : Point) (h : dist p q ≤ 1) :
    dist p q ≤ rT p q ∧ rT p q ≤ 2 * dist p q := by
  let d := dist p q
  have hd : 0 ≤ d := dist_nonneg
  let a : Fin 4 → ℝ := fun j => p j - q j
  have hle (j : Fin 4) : |a j| ≤ d := (Real.dist_eq ..) ▸ dist_le_pi_dist p q j
  have wrap (j : Fin 3) : toIocMod (by norm_num : (0:ℝ)<6) (-3) (a j.castSucc) = a j.castSucc := by
    apply (toIocMod_eq_self (by norm_num : (0:ℝ)<6)).mpr
    have e := abs_le.mp (hle j.castSucc)
    change d ≤ 1 at h
    constructor <;> linarith
  let E := (a 0)^2 + (a 1)^2 + (a 2)^2 + (a 3)^2
  have he : rT p q = Real.sqrt E := by
    unfold rT
    change Real.sqrt ((∑ j : Fin 3, |toIocMod _ (-3) (a j.castSucc)|^2)+(a 3)^2) = _
    simp only [wrap,sq_abs,Fin.sum_univ_three]
    rfl
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have maxle (j : Fin 4) : (a j)^2 ≤ E := by
    fin_cases j <;> dsimp [E] <;> nlinarith [sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 2),sq_nonneg (a 3)]
  have ds (j : Fin 4) : (a j)^2 ≤ d^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hle j) 2
  rw [he]
  constructor
  · apply (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr
    intro j
    rw [Real.dist_eq]
    exact (Real.le_sqrt (abs_nonneg _) hE).mpr (by simpa [a] using maxle j)
  · apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by dsimp [E]; change _ ≤ (2*d)^2; nlinarith [ds 0,ds 1,ds 2,ds 3]⟩

theorem root_two {x : ℝ} (hx : 0 ≤ x) : (2*x) ^ (1/3:ℝ) ≤ 2*x^(1/3:ℝ) := by
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx _)
  simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1/3:ℝ) ≤ 1))

theorem coarse_scale {x : ℝ} (hx : 1/2048 ≤ x) : 1 ≤ 16*x^(1/3:ℝ) := by
  have h : ((1/16:ℝ)^3) ^ (1/3:ℝ) ≤ x ^ (1/3:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith : (1/16:ℝ)^3 ≤ x) (by norm_num)
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)] at h
  norm_num at h
  linarith

/-- The 330 coarse/fine chart estimate on every original Hölder pair. -/
theorem chart_transfer (F : Point → KWFmu370.St) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hval : ∀ p ∈ KWMW268.Q0box 0, ‖F p‖ ≤ v)
    (hclose : ∀ p ∈ KWMW268.Q0box 0, ∀ q ∈ KWMW268.Q0box 0, dist p q ≤ p 3 / 2048 → 0 < rT p q →
      rT p q ≤ p 3 / 1024 → ‖F p-F q‖ ≤ w*(rT p q/p 3)^(1/3:ℝ)) :
    ChartBdd F ∧ KWFprime255.NN F ≤ 33*v + 2*w := by
  have h := norm_of_bounds hv (show 0 ≤ 32*v+2*w by positivity) hval (by
    intro p hp q hq hd hd'
    have hy := KWFprime255.pos3 hp
    let τ := dist p q / p 3
    have ht : 0 ≤ τ := (div_pos hd hy).le
    have htr := Real.rpow_nonneg ht (1/3:ℝ)
    by_cases hs : τ ≤ 1/2048
    · have ds : dist p q ≤ 1/2048 * p 3 := (div_le_iff₀ hy).mp hs
      have hy4 := hp.2.2
      have ⟨h1,h2⟩ := small_radius p q (by linarith)
      have e := hclose p hp q hq (by linarith) (hd.trans_le h1) (by linarith)
      have t : rT p q / p 3 ≤ 2*τ := by dsimp [τ]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h2 hy.le
      have b := (Real.rpow_le_rpow (div_nonneg (hd.le.trans h1) hy.le) t (by norm_num : (0:ℝ) ≤ 1/3)).trans (root_two ht)
      exact e.trans ((mul_le_mul_of_nonneg_left b hw).trans (by nlinarith [mul_nonneg hv htr]))
    · have hc := coarse_scale (le_of_not_ge hs)
      exact (norm_sub_le ..).trans (((add_le_add (hval p hp) (hval q hq))).trans (by
        change _ ≤ (32*v+2*w)*τ^(1/3:ℝ)
        nlinarith [mul_le_mul_of_nonneg_left hc hv,mul_nonneg hw htr])))
  exact ⟨h.1,h.2.trans_eq (by ring)⟩

end Input3Shell
