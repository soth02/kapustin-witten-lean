import Controls350
/-! Job 356: C1 at the concrete `L0` (350) from an explicit `XlamS` element with a LITERAL state.
* `sL = (0, bL)`, `bL 0 = e₁` (all other Higgs slots and the whole connection slot zero); `wL = b1(y) • sL`
  (272's height bump `KWMW272.b1`, tangentially constant, L-401bcedc9294).
* `wL_in_XlamS`: 272's `wX_in_XlamS` proof with the choice state `s0` replaced by the literal `sL`.
* `C1At356`: `KWL0350.C1At350` (Controls350.lean:103) verbatim with `KWMW272X.wX` replaced by `wL`; the gauge row
  (row 7) at `(0,0,0,1)` has component 2 equal to `[f e₀, e₁]₂ = f(1) = 1`.
* `d4_L0`: 330 D4 at `L0` (`∃ x ∈ XlamS k lam, L0 k x ≠ 0`), unconditional. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology

namespace KWC1356
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW268Seam KWMW272 KWL0321 KWL0350

/-- Literal Higgs-slot state: slot 0 is `e₁ = (0,1,0)`, slots 1..3 zero. -/
noncomputable def bL : KWStaticKWAlgebra.Fields := ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]

/-- Literal state `(a, b) = (0, bL)`. -/
noncomputable def sL : KWA1BackgroundInteraction.State := (0, bL)

theorem sL_ne : sL ≠ 0 := by
  intro h
  have := congrFun (congrFun (congrArg Prod.snd h) 0) 1
  simp [sL, bL] at this

noncomputable def hL (y : ℝ) : KWA1BackgroundInteraction.State := b1 y • sL

theorem hL_cd : ContDiff ℝ 2 hL := b1.contDiff.smul contDiff_const

/-- The witness `wL(x, y) = b1(y) • sL` on `M`. -/
noncomputable def wL (k : ℕ) : MState k := fun m => hL (m.2 : ℝ)

theorem T_wL (k : ℕ) {p : Point} (hp : p ∈ Q0box k) : T268 k (wL k) p = hL (p 3) := by
  simp only [T268, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp]; rfl

theorem hL_hasFDeriv (p : Point) :
    HasFDerivAt (fun q : Point => hL (q 3)) ((fderiv ℝ hL (p 3)).comp (ContinuousLinearMap.proj 3)) p := by
  have h1 : HasFDerivAt hL (fderiv ℝ hL (p 3)) (p 3) := ((hL_cd.differentiable (by norm_num)) (p 3)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Point => q 3) (ContinuousLinearMap.proj 3 : Point →L[ℝ] ℝ) p := hasFDerivAt_apply 3 p
  exact h1.comp p h2

noncomputable def kL (i : Fin 4) (y : ℝ) : KWA1BackgroundInteraction.State :=
  rS y • fderiv ℝ hL y ((Pi.single i (1:ℝ) : Point) 3)

theorem kL_cd (i : Fin 4) : ContDiff ℝ 1 (kL i) :=
  rS_contDiff.smul ((hL_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)

noncomputable def JL (y : ℝ) : ℝ := ‖hL y‖ ^ 2 + ∑ axis : Fin 4, ‖kL axis y‖ ^ 2

theorem JL_cont : Continuous JL :=
  (hL_cd.continuous.norm.pow 2).add (continuous_finset_sum _ fun i _ => ((kL_cd i).continuous.norm.pow 2))

theorem JL_zero {y : ℝ} (hy0 : y ∉ Icc (9/10 : ℝ) (11/10)) : JL y = 0 := by
  have ht : y ∉ tsupport hL := by
    intro h
    have h' : y ∈ tsupport (fun y => b1 y) := tsupport_smul_subset_left _ _ h
    rw [b1.tsupport_eq, Real.closedBall_eq_Icc] at h'
    have hr : b1.rOut = 1/10 := rfl
    rw [hr] at h'
    exact hy0 ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have h1 : hL y = 0 := image_eq_zero_of_nmem_tsupport ht
  have h2 : fderiv ℝ hL y = 0 := by
    rcases eq_or_ne (fderiv ℝ hL y) 0 with h0 | hne
    · exact h0
    · exact absurd (support_fderiv_subset ℝ (Function.mem_support.mpr hne)) ht
  simp [JL, kL, h1, h2]

theorem jet_eq (k : ℕ) {p : Point} (hp : p ∈ Q0box k) : scaledJet (T268 k (wL k)) p = JL (p 3) := by
  have hev : T268 k (wL k) =ᶠ[𝓝 p] (fun q : Point => hL (q 3)) :=
    Filter.eventually_of_mem ((KWMW268Seam.Q0box_open k).mem_nhds hp) fun q hq => T_wL k hq
  unfold scaledJet
  rw [T_wL k hp, hev.fderiv_eq, (hL_hasFDeriv p).fderiv]
  rfl

/-- (a) Membership of the literal-state witness in the seam-aware `X_λ` (every `k`, `λ`). -/
theorem wL_in_XlamS (k : ℕ) (lam : ℝ) : wL k ∈ XlamS k lam := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have ha : DifferentiableAt ℝ (fun q : Point => q 3) p := differentiableAt_apply 3 p
    have hh : DifferentiableAt ℝ (fun q : Point => hL (q 3)) p :=
      DifferentiableAt.comp (g := hL) (f := fun q : Point => q 3) p ((hL_cd.differentiable (by norm_num)) (p 3)) ha
    refine hh.differentiableWithinAt.congr (fun q hq => ?_) ?_
    · simp only [lift, dif_pos (show q 3 ∈ Icc (0:ℝ) 4 from ⟨hq.1.le, hq.2.le⟩)]; rfl
    · simp only [lift, dif_pos (show p 3 ∈ Icc (0:ℝ) 4 from ⟨hp.1.le, hp.2.le⟩)]; rfl
  · intro p hp
    have ha : DifferentiableAt ℝ (fun q : Point => q 3) p := differentiableAt_apply 3 p
    have hh : DifferentiableAt ℝ (fun q : Point => hL (q 3)) p :=
      DifferentiableAt.comp (g := hL) (f := fun q : Point => q 3) p ((hL_cd.differentiable (by norm_num)) (p 3)) ha
    exact hh.differentiableWithinAt.congr (fun q hq => T_wL k hq) (T_wL k hp)
  · set e : ℝ := -2 * lam - 1
    obtain ⟨BJ, hBJ⟩ := (isCompact_Icc (a := (9/10 : ℝ)) (b := 11/10)).exists_bound_of_continuousOn JL_cont.continuousOn
    set M : ℝ := ((9/10 : ℝ) ^ e + (11/10 : ℝ) ^ e) * |BJ|
    have hbound : ∀ p ∈ Q0box k, ENNReal.ofReal (weightedDensity lam (T268 k (wL k)) p) ≤ ENNReal.ofReal M := by
      intro p hp
      apply ENNReal.ofReal_le_ofReal
      unfold weightedDensity
      rw [jet_eq k hp]
      by_cases hy1 : p 3 ∈ Icc (9/10 : ℝ) (11/10)
      · have hr : rS (p 3) = p 3 := rS_lo (by linarith [hy1.2])
        rw [hr]
        have hJ0 : 0 ≤ JL (p 3) := by unfold JL; positivity
        have hJ : JL (p 3) ≤ |BJ| := by
          have := hBJ _ hy1; rw [Real.norm_eq_abs, abs_of_nonneg hJ0] at this; exact this.trans (le_abs_self _)
        have hpos : 0 < p 3 := by linarith [hy1.1]
        have hw : p 3 ^ e ≤ (9/10 : ℝ) ^ e + (11/10 : ℝ) ^ e := by
          have n1 : 0 ≤ (9/10 : ℝ) ^ e := Real.rpow_nonneg (by norm_num) _
          have n2 : 0 ≤ (11/10 : ℝ) ^ e := Real.rpow_nonneg (by norm_num) _
          rcases le_or_lt 0 e with he | he
          · have := Real.rpow_le_rpow hpos.le hy1.2 he; linarith
          · have := Real.rpow_le_rpow_of_exponent_nonpos (by norm_num : (0:ℝ) < 9/10) hy1.1 he.le; linarith
        exact mul_le_mul hw hJ hJ0 (by positivity)
      · rw [JL_zero hy1, mul_zero]; positivity
    calc ∫⁻ p in Q0box k, ENNReal.ofReal (weightedDensity lam (T268 k (wL k)) p)
        ≤ ∫⁻ _ in Q0box k, ENNReal.ofReal M := setLIntegral_mono' (KWMW268Seam.Q0box_open k).measurableSet hbound
      _ = ENNReal.ofReal M * volume (Q0box k) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (KWMW272X.Q0box_vol k)

/-! ## First test: `L0 (wL)` at one `Q0box` point. -/

/-- Evaluation point: the chart preimage of `(0,0,0,1)` (321's interior point). -/
noncomputable def m0 (k : ℕ) : MPt k := proj k _ (Q0box_y (KWL0321C.ip_mem k))

theorem chart_m0 (k : ℕ) : chart k (m0 k) = KWA1CoefficientControls.interiorPoint :=
  KWMW268N.chart_proj k (KWL0321C.ip_mem k)

/-- The constant correction with value `sL`. -/
noncomputable def wC : Correction := (fun _ => sL.1, fun _ => sL.2)

theorem ev_wC (k : ℕ) : correctionValue (corrOf (T268 k (wL k))) =ᶠ[𝓝 KWA1CoefficientControls.interiorPoint]
    correctionValue wC := by
  have hU : IsOpen (Q0box k ∩ (fun q : Point => q 3) ⁻¹' ball 1 (1/20)) :=
    (KWMW268Seam.Q0box_open k).inter (isOpen_ball.preimage (continuous_apply 3))
  have hp : KWA1CoefficientControls.interiorPoint ∈ Q0box k ∩ (fun q : Point => q 3) ⁻¹' ball 1 (1/20) :=
    ⟨KWL0321C.ip_mem k, by simp [KWA1CoefficientControls.interiorPoint]⟩
  filter_upwards [hU.mem_nhds hp] with q hq
  show ((T268 k (wL k) q).1, (T268 k (wL k) q).2) = (sL.1, sL.2)
  rw [T_wL k hq.1, hL, b1.one_of_mem_closedBall (ball_subset_closedBall hq.2), one_smul]

theorem wC_diff : DifferentiableAt ℝ (correctionValue wC) KWA1CoefficientControls.interiorPoint := by
  show DifferentiableAt ℝ (fun _ => (sL.1, sL.2)) _
  exact differentiableAt_const _

theorem deriv0 (p : Point) :
    KWStaticKWReconstruction.derivatives (fun _ => (0 : KWStaticKWAlgebra.Fields)) p = 0 := by
  funext axis i c
  show deriv (fun _ : ℝ => (0 : ℝ)) (p axis) = 0
  exact deriv_const _ _

/-- The 149 operator of the constant literal correction: gauge row (7), component 2, equals `1` at `(0,0,0,1)`. -/
theorem P149_wC_value : P149 wC KWA1CoefficientControls.interiorPoint 7 2 = 1 := by
  have hf : f149 (KWA1CoefficientControls.interiorPoint 3) = 1 := by
    rw [f149_lo (by simp [KWA1CoefficientControls.interiorPoint])]
    simp [KWA1CoefficientControls.interiorPoint]
  simp [KWA1Operator.physicalLinear, KWOperatorConjugation.gaugeS, KWOperatorConjugation.cov,
    KWStaticKWReconstruction.derivatives, KWStaticKWAlgebra.bracket, bg149, wC, sL, bL, hf,
    KWA4NahmTau.standardTriad, deriv0]

/-- First test: `L0 (wL)` evaluated at the `Q0box` point `m0` (gauge row, component 2). -/
theorem L0_wL_m0 (k : ℕ) : L0 k (wL k) (m0 k) 7 2 = 1 := by
  rw [KWL0350.hL0_row k 0 (wL_in_XlamS k 0) (m0 k) (by rw [chart_m0]; exact KWL0321C.ip_mem k), chart_m0]
  show P149 _ _ 7 2 = 1
  rw [P149_local _ wC _ (ev_wC k) wC_diff]
  exact P149_wC_value

/-! ## (b) C1At350 at the literal witness; (c) 330 D4 at `L0`. -/

/-- `KWL0350.C1At350` (Controls350.lean:103) verbatim, with the witness `KWMW272X.wX` replaced by `wL`. -/
def C1At356 (k : ℕ) : Prop :=
  ∃ m : MPt k, chart k m ∈ Q0box k ∧
    KWA1Operator.physicalLinear bg149 (corrOf (T268 k (wL k))) (chart k m) ≠ 0

theorem c1At356 (k : ℕ) : C1At356 k := by
  refine ⟨m0 k, by rw [chart_m0]; exact KWL0321C.ip_mem k, fun h => ?_⟩
  have e := congrFun (congrFun h 7) 2
  rw [chart_m0] at e
  have e' : P149 (corrOf (T268 k (wL k))) KWA1CoefficientControls.interiorPoint 7 2 = 0 := e
  rw [P149_local _ wC _ (ev_wC k) wC_diff, P149_wC_value] at e'
  exact one_ne_zero e'

/-- C1 at `L0`: the literal-state witness has nonzero `L0`-image (every `k`). -/
theorem L0_wL_ne (k : ℕ) : L0 k (wL k) ≠ 0 := by
  intro h
  have := L0_wL_m0 k
  rw [h] at this
  simp at this

/-- **330 D4 at `L0`** (unconditional): some element of `XlamS k lam` has nonzero `L0`-image. -/
theorem d4_L0 (k : ℕ) (lam : ℝ) : ∃ x ∈ XlamS k lam, L0 k x ≠ 0 :=
  ⟨wL k, wL_in_XlamS k lam, L0_wL_ne k⟩

end KWC1356
