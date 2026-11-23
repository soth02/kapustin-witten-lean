import FprimeNorm257
/-! Job fprime-norm-257-82870a, (R2) closure: the carrier fact `WYMem w` (`g_w = y⁻¹ • w ∈ F_mu` at
`(0, 1/3, 0)`) for every `w`, through the accepted one-variable profile lemma `KWMW272.c0_of_profile`, and the
explicit coordinate `w0 = (e₀ ⊗ e₀, 0)` of norm one, giving the explicit class `q1₀ : Fprime` with `Nf q1₀ = 1`. -/
noncomputable section
set_option linter.unusedSectionVars false

namespace KWFprime257
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWFmu387 KWGraph545 KWFprime255

/-- `κ y = (1 + s(y-1)(y-1))⁻¹`: smooth everywhere, equal to `y⁻¹` for `y ≥ 2`. -/
noncomputable def kap (y : ℝ) : ℝ := (1 + Real.smoothTransition (y - 1) * (y - 1))⁻¹

theorem kap_den_ne (y : ℝ) : 1 + Real.smoothTransition (y - 1) * (y - 1) ≠ 0 := by
  rcases le_or_lt y 1 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : y - 1 ≤ 0)]; norm_num
  · have := mul_nonneg (Real.smoothTransition.nonneg (y - 1)) (by linarith : (0:ℝ) ≤ y - 1)
    linarith

/-- `ψ y = 1 + s(y-2)(4-2y) κ y`, the smooth profile of `rS y / y` on `(0, 4)`. -/
noncomputable def psi (y : ℝ) : ℝ := 1 + Real.smoothTransition (y - 2) * (4 - 2 * y) * kap y

theorem st_cd (c : ℝ) : ContDiff ℝ 1 (fun y : ℝ => Real.smoothTransition (y - c)) :=
  (by simpa using (Real.smoothTransition.contDiff (n := 1)) : ContDiff ℝ 1 Real.smoothTransition).comp
    (contDiff_id.sub contDiff_const)

theorem kap_cd : ContDiff ℝ 1 kap :=
  (contDiff_const.add ((st_cd 1).mul (contDiff_id.sub contDiff_const))).inv kap_den_ne

theorem psi_cd : ContDiff ℝ 1 psi :=
  contDiff_const.add (((st_cd 2).mul (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul kap_cd)

theorem rS_div_eq_psi {y : ℝ} (h0 : 0 < y) : rS y * y⁻¹ = psi y := by
  rcases le_or_lt y 2 with h | h
  · rw [rS_lo h, mul_inv_cancel₀ h0.ne', psi,
      Real.smoothTransition.zero_of_nonpos (by linarith : y - 2 ≤ 0)]; ring
  · have hk : kap y = y⁻¹ := by
      rw [kap, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ y - 1)]; congr 1; ring
    rw [psi, hk]
    have e : rS y = y + Real.smoothTransition (y - 2) * (4 - 2 * y) := by unfold rS; ring
    rw [e]; field_simp

/-- Cut-off equal to `1` on `[-1/2, 9/2] ⊇ (0, 4)`. -/
noncomputable def chi : ContDiffBump (2 : ℝ) := ⟨5/2, 3, by norm_num, by norm_num⟩

/-- The compactly supported `C¹` profile. -/
noncomputable def Phi (w : St) (y : ℝ) : St := chi y • (psi y • w)

theorem Phi_cs (w : St) : HasCompactSupport (Phi w) := chi.hasCompactSupport.smul_right

theorem Phi_cd (w : St) : ContDiff ℝ 1 (Phi w) :=
  (chi.contDiff).smul (psi_cd.smul contDiff_const)

theorem wt_gw_eq (w : St) {p : Point} (hp : p ∈ Q0box 0) : wt 0 0 (gw w) p = Phi w (p 3) := by
  have h0 : 0 < p 3 := pos3 hp
  have h4 : p 3 < 4 := hp.2.2
  have hchi : chi (p 3) = 1 := chi.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> norm_num [chi] <;> linarith)
  have hexp : (-((0:ℝ) - 1)) = 1 := by norm_num
  simp only [wt]
  rw [TV_gw w hp, hexp, Real.rpow_one, Phi, hchi, one_smul, fw, smul_smul, rS_div_eq_psi h0]

/-- (R2 carrier fact) `g_w ∈ F_mu` at `(0, 1/3, 0)`, for every `w`. -/
theorem WYMem_all (w : St) : WYMem w := by
  obtain ⟨C0, hC0, h⟩ := c0_of_profile 0 (Phi w) (Phi_cs w) (Phi_cd w)
  exact ⟨C0, hC0, h C0 le_rfl _ (fun p hp => wt_gw_eq w hp)⟩

/-- The explicit coordinate: first component `A`, index `0`, Lie-algebra coordinate `0`. -/
noncomputable def w0 : St := (Pi.single 0 (Pi.single 0 (1 : ℝ)), 0)

theorem w0_norm : ‖w0‖ = 1 := by
  simp [w0, Prod.norm_def, Pi.norm_single]

/-- (R2) The explicit `w/y` class. -/
noncomputable def q1₀ : Fprime := q1 w0 w0_norm (WYMem_all w0)

theorem Nf_q1₀ : Nf q1₀ = 1 := Nf_q1 w0 w0_norm (WYMem_all w0)

theorem norm_q1₀ : ‖q1₀‖ = 1 := Nf_q1₀

theorem q1₀_ne_zero : q1₀ ≠ 0 := q1_ne_zero w0 w0_norm (WYMem_all w0)

end KWFprime257
