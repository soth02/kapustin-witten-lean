import Partials318
/-! Job 318 (successor first test, attempted in budget): the per-partial modulus of `fderiv (FwS k mu v)` on one
height-windowed chart box `Box k α β` (0 < α < β < 4), from HmuG's cube-local derivative clause. -/
noncomputable section
open Set Filter Metric
open scoped Topology

namespace KWG2318
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHoelder283S KWG1305S

theorem rS_ge_min {y : ℝ} (h0 : 0 ≤ y) (h4 : y ≤ 4) : min y (4 - y) ≤ rS y := by
  have s0 := Real.smoothTransition.nonneg (y - 2)
  have s1 := Real.smoothTransition.le_one (y - 2)
  unfold rS
  have a1 := min_le_left y (4 - y)
  have a2 := min_le_right y (4 - y)
  nlinarith

theorem partial_modulus_box {k : ℕ} {mu : ℝ} {v : MState k} (hv : v ∈ HmuS k mu) {α β : ℝ}
    (h0 : 0 < α) (hab : α < β) (h4 : β < 4) (i : Fin 4) :
    ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Box k α β, ∀ z ∈ Box k α β, dist y z < δ →
      ‖fderiv ℝ (FwS k mu v) y (Pi.single i 1) - fderiv ℝ (FwS k mu v) z (Pi.single i 1)‖ < ε := by
  intro ε hε
  have hv' := hv
  obtain ⟨-, -, C, hC, -, hder⟩ := hv'
  set D := fun p => fderiv ℝ (FwS k mu v) p (Pi.single i 1)
  set g := fun p : Point => rS (p 3) • D p
  set m := min α (4 - β)
  have hm : 0 < m := lt_min h0 (by linarith)
  have hbox : ∀ p ∈ Box k α β, p ∈ Q0box k := fun p hp => Box_sub h0.le h4.le hp
  have h3 : ∀ p ∈ Box k α β, α < p 3 ∧ p 3 < β := fun p hp => by
    have := hp 3 (mem_univ _); simpa using this
  have hr : ∀ p ∈ Box k α β, m ≤ rS (p 3) := fun p hp => by
    have := h3 p hp
    refine le_trans ?_ (rS_ge_min (by linarith) (by linarith))
    exact le_min (le_trans (min_le_left _ _) this.1.le) (le_trans (min_le_right _ _) (by linarith))
  have hgs : ∀ p ∈ Box k α β, ‖g p‖ ≤ C := fun p hp => by
    have := (hder i).1 p (hbox p hp)
    simp only [g, D]; rw [fderiv_FwS_box k mu v (hbox p hp)]; exact this
  have hgh : ∀ p ∈ Box k α β, ∀ q ∈ Box k α β, dist p q ≤ rS (p 3) / 2 →
      ‖g p - g q‖ ≤ C * (dist p q / rS (p 3)) ^ (1/3 : ℝ) := fun p hp q hq hpq => by
    have := (hder i).2 p (hbox p hp) q (hbox q hq) hpq
    simp only [g, D]; rw [fderiv_FwS_box k mu v (hbox p hp), fderiv_FwS_box k mu v (hbox q hq)]; exact this
  -- modulus of the Hoelder term
  have hT : Tendsto (fun d : ℝ => C * (d / m) ^ (1/3 : ℝ)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun d : ℝ => C * (d / m) ^ (1/3 : ℝ)) :=
      continuous_const.mul ((continuous_id.div_const m).rpow_const fun _ => Or.inr (by norm_num))
    have := hc.tendsto 0
    simpa [Real.zero_rpow (show (1/3 : ℝ) ≠ 0 by norm_num)] using this
  obtain ⟨δ1, hδ1, h1⟩ := Metric.tendsto_nhds_nhds.1 hT (ε * m / 2) (by positivity)
  -- modulus of rS on [0,4]
  have hu : UniformContinuousOn rS (Icc 0 4) :=
    isCompact_Icc.uniformContinuousOn_of_continuous rS_cont.continuousOn
  obtain ⟨δ2, hδ2, h2⟩ := Metric.uniformContinuousOn_iff.1 hu (ε * m ^ 2 / (2 * (C + 1))) (by positivity)
  refine ⟨min (m / 2) (min δ1 δ2), by positivity, fun y hy z hz hyz => ?_⟩
  have d1 : dist y z < m / 2 := lt_of_lt_of_le hyz (min_le_left _ _)
  have d2 : dist y z < δ1 := lt_of_lt_of_le hyz ((min_le_right _ _).trans (min_le_left _ _))
  have d3 : dist y z < δ2 := lt_of_lt_of_le hyz ((min_le_right _ _).trans (min_le_right _ _))
  have ry := hr y hy
  have rz := hr z hz
  have ry0 : rS (y 3) ≠ 0 := by linarith
  have rz0 : rS (z 3) ≠ 0 := by linarith
  have ey : D y = (rS (y 3))⁻¹ • g y := by simp only [g]; rw [inv_smul_smul₀ ry0]
  have ez : D z = (rS (z 3))⁻¹ • g z := by simp only [g]; rw [inv_smul_smul₀ rz0]
  have split : D y - D z = (rS (y 3))⁻¹ • (g y - g z) + ((rS (y 3))⁻¹ - (rS (z 3))⁻¹) • g z := by
    rw [ey, ez, smul_sub, sub_smul]; abel
  -- term 1
  have t1 : ‖g y - g z‖ < ε * m / 2 := by
    have hh := hgh y hy z hz (by linarith)
    have hmono : (dist y z / rS (y 3)) ^ (1/3 : ℝ) ≤ (dist y z / m) ^ (1/3 : ℝ) :=
      Real.rpow_le_rpow (div_nonneg dist_nonneg (by linarith)) (div_le_div_of_nonneg_left dist_nonneg hm ry)
        (by norm_num)
    have := h1 (x := dist y z) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]; exact d2)
    rw [Real.dist_eq, sub_zero] at this
    have := le_abs_self (C * (dist y z / m) ^ (1/3 : ℝ))
    nlinarith [mul_le_mul_of_nonneg_left hmono hC]
  -- term 2
  have t2 : |rS (y 3) - rS (z 3)| < ε * m ^ 2 / (2 * (C + 1)) := by
    have hy3 := h3 y hy; have hz3 := h3 z hz
    have := h2 (y 3) ⟨by linarith, by linarith⟩ (z 3) ⟨by linarith, by linarith⟩
      (lt_of_le_of_lt (by rw [Real.dist_eq]; exact dist_le_pi_dist y z 3 |>.trans_eq' (Real.dist_eq _ _).symm) d3)
    rwa [Real.dist_eq] at this
  have inv_diff : |(rS (y 3))⁻¹ - (rS (z 3))⁻¹| ≤ |rS (y 3) - rS (z 3)| / m ^ 2 := by
    rw [inv_sub_inv ry0 rz0, abs_div, abs_mul, abs_of_pos (by linarith : 0 < rS (y 3)),
      abs_of_pos (by linarith : 0 < rS (z 3)), abs_sub_comm]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
  calc ‖D y - D z‖ = ‖(rS (y 3))⁻¹ • (g y - g z) + ((rS (y 3))⁻¹ - (rS (z 3))⁻¹) • g z‖ := by rw [split]
    _ ≤ (rS (y 3))⁻¹ * ‖g y - g z‖ + |(rS (y 3))⁻¹ - (rS (z 3))⁻¹| * C := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith))]
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hgs z hz) (abs_nonneg _)
    _ < ε / 2 + ε / 2 := by
        apply add_lt_add_of_lt_of_le
        · calc (rS (y 3))⁻¹ * ‖g y - g z‖ ≤ m⁻¹ * ‖g y - g z‖ :=
                mul_le_mul_of_nonneg_right (inv_anti₀ hm ry) (norm_nonneg _)
            _ < m⁻¹ * (ε * m / 2) := mul_lt_mul_of_pos_left t1 (inv_pos.2 hm)
            _ = ε / 2 := by field_simp
        · calc |(rS (y 3))⁻¹ - (rS (z 3))⁻¹| * C ≤ (|rS (y 3) - rS (z 3)| / m ^ 2) * C :=
                mul_le_mul_of_nonneg_right inv_diff hC
            _ ≤ (ε * m ^ 2 / (2 * (C + 1)) / m ^ 2) * C := by gcongr
            _ = ε / 2 * (C / (C + 1)) := by field_simp; ring
            _ ≤ ε / 2 := by
                have : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
                nlinarith
    _ = ε := by ring

end KWG2318
