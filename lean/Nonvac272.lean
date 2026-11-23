import Seam272
/-! Job 272: a nonzero element of the seam-aware `X_λ` for every `k`, `λ` (re-establishes 268's
`wit_in_Xlam` on the new carrier): the tangentially constant height profile `wX = hy(y)`. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology

namespace KWMW272X
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW268Seam KWMW272

noncomputable def wX (k : ℕ) : MState k := fun m => hy (m.2 : ℝ)

theorem T_wX (k : ℕ) {p : Point} (hp : p ∈ Q0box k) : T268 k (wX k) p = hy (p 3) := by
  simp only [T268, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp]; rfl

/-- Scalar jet profile. -/
noncomputable def Jy (y : ℝ) : ℝ := ‖hy y‖ ^ 2 + ∑ axis : Fin 4, ‖kprof axis y‖ ^ 2

theorem Jy_cont : Continuous Jy :=
  (hy_cd.continuous.norm.pow 2).add (continuous_finset_sum _ fun i _ => ((kprof_cd i).continuous.norm.pow 2))

theorem Jy_zero {y : ℝ} (hy0 : y ∉ Icc (9/10 : ℝ) (11/10)) : Jy y = 0 := by
  have ht : y ∉ tsupport hy := by
    intro h
    have h' : y ∈ tsupport (fun y => b1 y) := tsupport_smul_subset_left _ _ h
    rw [b1.tsupport_eq, Real.closedBall_eq_Icc] at h'
    have hr : b1.rOut = 1/10 := rfl
    rw [hr] at h'
    exact hy0 ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have h1 : hy y = 0 := image_eq_zero_of_nmem_tsupport ht
  have h2 : fderiv ℝ hy y = 0 := by
    rcases eq_or_ne (fderiv ℝ hy y) 0 with h0 | hne
    · exact h0
    · exact absurd (support_fderiv_subset ℝ (Function.mem_support.mpr hne)) ht
  simp [Jy, kprof, h1, h2]

theorem jet_eq (k : ℕ) {p : Point} (hp : p ∈ Q0box k) : scaledJet (T268 k (wX k)) p = Jy (p 3) := by
  have hev : T268 k (wX k) =ᶠ[𝓝 p] (fun q : Point => hy (q 3)) :=
    Filter.eventually_of_mem ((Q0box_open k).mem_nhds hp) fun q hq => T_wX k hq
  unfold scaledJet
  rw [T_wX k hp, hev.fderiv_eq, (hy_hasFDeriv p).fderiv]
  rfl

theorem Q0box_abs {k : ℕ} {p : Point} (hp : p ∈ Q0box k) (i : Fin 4) : |p i| ≤ a k + 4 := by
  have ha := a_pos k
  induction i using Fin.lastCases with
  | last =>
    show |p 3| ≤ a k + 4
    rw [abs_le]; exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  | cast j =>
    have := hp.1 j
    rw [abs_le]; constructor <;> linarith [this.1, this.2]

theorem Q0box_vol (k : ℕ) : volume (Q0box k) < ⊤ := by
  have hs : Q0box k ⊆ Icc (fun _ : Fin 4 => -(a k + 4)) (fun _ => a k + 4) := fun p hp =>
    ⟨fun i => (abs_le.mp (Q0box_abs hp i)).1, fun i => (abs_le.mp (Q0box_abs hp i)).2⟩
  exact (measure_mono hs).trans_lt isCompact_Icc.measure_lt_top

theorem wX_in_XlamS (k : ℕ) (lam : ℝ) : wX k ∈ XlamS k lam := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have ha : DifferentiableAt ℝ (fun q : Point => q 3) p := differentiableAt_apply 3 p
    have hh : DifferentiableAt ℝ (fun q : Point => hy (q 3)) p :=
      DifferentiableAt.comp (g := hy) (f := fun q : Point => q 3) p ((hy_cd.differentiable (by norm_num)) (p 3)) ha
    refine hh.differentiableWithinAt.congr (fun q hq => ?_) ?_
    · simp only [lift, dif_pos (show q 3 ∈ Icc (0:ℝ) 4 from ⟨hq.1.le, hq.2.le⟩)]; rfl
    · simp only [lift, dif_pos (show p 3 ∈ Icc (0:ℝ) 4 from ⟨hp.1.le, hp.2.le⟩)]; rfl
  · intro p hp
    have ha : DifferentiableAt ℝ (fun q : Point => q 3) p := differentiableAt_apply 3 p
    have hh : DifferentiableAt ℝ (fun q : Point => hy (q 3)) p :=
      DifferentiableAt.comp (g := hy) (f := fun q : Point => q 3) p ((hy_cd.differentiable (by norm_num)) (p 3)) ha
    exact hh.differentiableWithinAt.congr (fun q hq => T_wX k hq) (T_wX k hp)
  · set e : ℝ := -2 * lam - 1
    obtain ⟨BJ, hBJ⟩ := (isCompact_Icc (a := (9/10 : ℝ)) (b := 11/10)).exists_bound_of_continuousOn Jy_cont.continuousOn
    set M : ℝ := ((9/10 : ℝ) ^ e + (11/10 : ℝ) ^ e) * |BJ|
    have hbound : ∀ p ∈ Q0box k, ENNReal.ofReal (weightedDensity lam (T268 k (wX k)) p) ≤ ENNReal.ofReal M := by
      intro p hp
      apply ENNReal.ofReal_le_ofReal
      unfold weightedDensity
      rw [jet_eq k hp]
      by_cases hy1 : p 3 ∈ Icc (9/10 : ℝ) (11/10)
      · have hr : rS (p 3) = p 3 := rS_lo (by linarith [hy1.2])
        rw [hr]
        have hJ0 : 0 ≤ Jy (p 3) := by unfold Jy; positivity
        have hJ : Jy (p 3) ≤ |BJ| := by
          have := hBJ _ hy1; rw [Real.norm_eq_abs, abs_of_nonneg hJ0] at this; exact this.trans (le_abs_self _)
        have hpos : 0 < p 3 := by linarith [hy1.1]
        have hw : p 3 ^ e ≤ (9/10 : ℝ) ^ e + (11/10 : ℝ) ^ e := by
          have n1 : 0 ≤ (9/10 : ℝ) ^ e := Real.rpow_nonneg (by norm_num) _
          have n2 : 0 ≤ (11/10 : ℝ) ^ e := Real.rpow_nonneg (by norm_num) _
          rcases le_or_lt 0 e with he | he
          · have := Real.rpow_le_rpow hpos.le hy1.2 he; linarith
          · have := Real.rpow_le_rpow_of_exponent_nonpos (by norm_num : (0:ℝ) < 9/10) hy1.1 he.le; linarith
        exact mul_le_mul hw hJ hJ0 (by positivity)
      · rw [Jy_zero hy1, mul_zero]; positivity
    calc ∫⁻ p in Q0box k, ENNReal.ofReal (weightedDensity lam (T268 k (wX k)) p)
        ≤ ∫⁻ _ in Q0box k, ENNReal.ofReal M := setLIntegral_mono' (Q0box_open k).measurableSet hbound
      _ = ENNReal.ofReal M * volume (Q0box k) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Q0box_vol k)

theorem wX_ne_zero (k : ℕ) : wX k ≠ 0 := by
  intro h
  have e := congrFun h ((fun _ => 0), ⟨1, by norm_num, by norm_num⟩)
  have hb : b1 1 = 1 := b1.one_of_mem_closedBall (mem_closedBall_self (by norm_num [b1]))
  simp only [wX, hy, hb, one_smul, Pi.zero_apply] at e
  exact s0_ne e

/-- Non-vacuity of the seam-aware `X_λ` (re-establishes `wit_in_Xlam` on the new carrier). -/
theorem XlamS_nonzero (k : ℕ) (lam : ℝ) : ∃ w ∈ XlamS k lam, w ≠ 0 := ⟨wX k, wX_in_XlamS k lam, wX_ne_zero k⟩

end KWMW272X

#print axioms KWMW272X.wX_in_XlamS
#print axioms KWMW272X.XlamS_nonzero
