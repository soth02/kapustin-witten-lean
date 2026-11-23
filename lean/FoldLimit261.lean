import FprimeLimit261
/-! Job fprime-limit-261-524fc8: the F-old `C0Bound` estimate (703 P4) for a `RhoBound` field and the
`FmuSub` membership of the raw limit state `Ulim q`. -/
noncomputable section
set_option linter.unusedSectionVars false

namespace KWFprimeLimit261
open Filter Topology KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWFmu387 KWGraph545 KWFprime255 KWFprime257

theorem rS_le_self {y : ℝ} (h0 : 0 ≤ y) : rS y ≤ y := by
  rcases le_or_lt y 2 with h | h
  · rw [rS_lo h]
  · have e : rS y = y + Real.smoothTransition (y - 2) * (4 - 2 * y) := by unfold rS; ring
    have := mul_nonneg (Real.smoothTransition.nonneg (y - 2)) (by linarith : (0:ℝ) ≤ 2 * y - 4)
    rw [e]; nlinarith

/-- `b = rS / y` (= `psi`) is Lipschitz on `[0,4]` (explicit-existence form, `psi` is `C¹`). -/
theorem psi_lip : ∃ L, 0 ≤ L ∧ ∀ y ∈ Set.Icc (0:ℝ) 4, ∀ y' ∈ Set.Icc (0:ℝ) 4, |psi y - psi y'| ≤ L * |y - y'| := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((psi_cd.continuous_deriv le_rfl).continuousOn (s := Set.Icc (0:ℝ) 4))
  refine ⟨max C 0, le_max_right _ _, fun y hy y' hy' => ?_⟩
  have := (convex_Icc (0:ℝ) 4).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (psi_cd.differentiable le_rfl) x) (fun x hx => (hC x hx).trans (le_max_left C 0)) hy' hy
  simpa [Real.norm_eq_abs] using this

theorem psi_pos_le {y : ℝ} (h0 : 0 < y) (h4 : y < 4) : 0 < psi y ∧ psi y ≤ 1 := by
  rw [← rS_div_eq_psi h0]
  refine ⟨mul_pos (rS_pos h0 h4) (inv_pos.2 h0), ?_⟩
  rw [← div_eq_mul_inv, div_le_one h0]; exact rS_le_self h0.le

/-- F-old: for a `RhoBound M` field `g`, `psi(y) • g` satisfies the old `C0Bound` with `M (1 + 4 L)`. -/
theorem Fold {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hLip : ∀ y ∈ Set.Icc (0:ℝ) 4, ∀ y' ∈ Set.Icc (0:ℝ) 4, |psi y - psi y'| ≤ L * |y - y'|)
    {g : Point → St} (hg : RhoBound M g) :
    C0Bound 0 (1/3) (M * (1 + 4 * L)) (fun p => psi (p 3) • g p) := by
  have hML : M ≤ M * (1 + 4 * L) := by nlinarith
  refine ⟨fun p hp => ?_, fun p hp p' hp' hd => ?_⟩
  · obtain ⟨h1, h2⟩ := psi_pos_le hp.2.1 hp.2.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1]
    calc psi (p 3) * ‖g p‖ ≤ 1 * M := mul_le_mul h2 (hg.1 p hp) (norm_nonneg _) zero_le_one
      _ ≤ _ := by linarith
  · set d := dist p p'
    have hy := hp.2.1
    have hr := rS_pos hp.2.1 hp.2.2
    have hrle := rS_le_self hy.le
    have hd' : d ≤ p 3 / 2 := hd.trans (by linarith)
    obtain ⟨b1, b2⟩ := psi_pos_le hp.2.1 hp.2.2
    have t0 : 0 ≤ d / rS (p 3) := div_nonneg dist_nonneg hr.le
    have t1 : d / rS (p 3) ≤ 1 := by rw [div_le_one hr]; linarith
    have hA : (d / p 3) ^ (1/3 : ℝ) ≤ (d / rS (p 3)) ^ (1/3 : ℝ) :=
      Real.rpow_le_rpow (div_nonneg dist_nonneg hy.le) (div_le_div_of_nonneg_left dist_nonneg hr hrle) (by norm_num)
    have hB : d / rS (p 3) ≤ (d / rS (p 3)) ^ (1/3 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge' t0 t1 (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (1/3:ℝ) ≤ 1)
      simpa using this
    have hd4 : d ≤ 4 * (d / rS (p 3)) := by
      have h4 := rS_le4 hy.le hp.2.2.le
      have : d = rS (p 3) * (d / rS (p 3)) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right h4 t0 |>.trans (le_of_eq (by field_simp))
    have h3 : |p 3 - p' 3| ≤ d := by
      have := dist_le_pi_dist p p' 3; rwa [Real.dist_eq] at this
    have hlip := hLip (p 3) ⟨hy.le, hp.2.2.le⟩ (p' 3) ⟨hp'.2.1.le, hp'.2.2.le⟩
    have hgq := hg.1 p' hp'
    have hgd := hg.2 p hp p' hp' hd'
    have hs : ‖psi (p 3) • g p - psi (p' 3) • g p'‖
        ≤ psi (p 3) * ‖g p - g p'‖ + |psi (p 3) - psi (p' 3)| * ‖g p'‖ := by
      have e : psi (p 3) • g p - psi (p' 3) • g p' = psi (p 3) • (g p - g p') + (psi (p 3) - psi (p' 3)) • g p' := by
        rw [smul_sub, sub_smul]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos b1]
    set t := (d / rS (p 3)) ^ (1/3 : ℝ)
    have ht0 : 0 ≤ t := Real.rpow_nonneg t0 _
    calc ‖psi (p 3) • g p - psi (p' 3) • g p'‖
        ≤ psi (p 3) * ‖g p - g p'‖ + |psi (p 3) - psi (p' 3)| * ‖g p'‖ := hs
      _ ≤ 1 * (M * t) + (L * d) * M := by
          refine add_le_add (mul_le_mul b2 (hgd.trans (mul_le_mul_of_nonneg_left hA hM)) (norm_nonneg _) zero_le_one)
            (mul_le_mul (hlip.trans (mul_le_mul_of_nonneg_left h3 hL)) hgq (norm_nonneg _) (mul_nonneg hL dist_nonneg))
      _ ≤ 1 * (M * t) + (L * (4 * t)) * M := by
          have : d ≤ 4 * t := hd4.trans (by linarith)
          have := mul_le_mul_of_nonneg_left this hL
          nlinarith
      _ = M * (1 + 4 * L) * t := by ring

/-- The weighted realization of the raw limit state on the open cell. -/
theorem wt_Ulim (q : ℕ → Fprime) {p : Point} (hp : p ∈ Q0box 0) :
    wt 0 0 (Ulim q) p = psi (p 3) • gLim q p := by
  simp only [wt]
  rw [TV_Ulim q hp, smul_smul, show (-((0:ℝ) - 1)) = 1 by norm_num, Real.rpow_one, rS_div_eq_psi hp.2.1]

/-- `U ∈ FmuSub 0 St (1/3) 0` for every `Nf`-Cauchy sequence. -/
theorem Ulim_mem {q : ℕ → Fprime} (hq : CauchySeq q) : Ulim q ∈ FmuSub 0 St (1/3) 0 := by
  obtain ⟨M, hM, hMb⟩ := cauchy_bound hq
  obtain ⟨L, hL, hLip⟩ := psi_lip
  have hF := Fold hM hL hLip (rho_gLim hq hMb)
  refine ⟨M * (1 + 4 * L), by positivity, ?_, ?_⟩
  · intro p hp; rw [wt_Ulim q hp]; exact hF.1 p hp
  · intro p hp p' hp' hd; rw [wt_Ulim q hp, wt_Ulim q hp']; exact hF.2 p hp p' hp' hd

/-- The raw limit class in the old quotient (`mkQ'`), with its chart theorem. -/
def clsLim {q : ℕ → Fprime} (hq : CauchySeq q) : FmuQ 0 St (1/3) 0 := mkQ' 0 St (1/3) 0 ⟨Ulim q, Ulim_mem hq⟩

theorem TVq_clsLim {q : ℕ → Fprime} (hq : CauchySeq q) {p : Point} (hp : p ∈ Q0box 0) :
    TVq 0 St (1/3) 0 (clsLim hq) p = (p 3)⁻¹ • gLim q p := by
  rw [clsLim, TVq_mk]; exact TV_Ulim q hp

/-- C1 chart control: the normalized field of the raw limit class is `gLim q` on the open cell. -/
theorem yField_clsLim {q : ℕ → Fprime} (hq : CauchySeq q) {p : Point} (hp : p ∈ Q0box 0) :
    p 3 • TVq 0 St (1/3) 0 (clsLim hq) p = gLim q p := by
  rw [TVq_clsLim hq hp, smul_smul, mul_inv_cancel₀ hp.2.1.ne', one_smul]

end KWFprimeLimit261
