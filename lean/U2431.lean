import Controls419
import Refute414
import Prof431
/-! Job 431: ORDINARY-ONESIDED-U2-Lean. (b) `mem_HmuSW_of_C1`: weighted-Holder membership for a C^1 profile
(the 419 generic `vW_in_HmuSW` asks `ContDiff 2`, used only for the derivative clause through `kprofW`); here the
weighted derivative profile `kprofW r Psi i` need only agree on the open height interval `(0,4)` with a C^1
compactly supported function. (c) `u2_KsetS1` (414 Kset rows moved to the primed carrier) and `u2_HmuS1_of_prof`
(`u2 ∈ HmuS1 k mu` from the scalar profile datum `U2Prof mu`). -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology

namespace KWOneSidedU2431
open KWTargetPerturbation KWMW268 KWMW272 KWL0321 KWConjB410 KWOneSided419 KWOneSided419C KWConjB414

theorem prof_hasFDeriv (phi : ℝ → KWA1BackgroundInteraction.State) (hd : ContDiff ℝ 1 phi) (p : Point) :
    HasFDerivAt (fun q : Point => phi (q 3)) ((fderiv ℝ phi (p 3)).comp (ContinuousLinearMap.proj 3)) p := by
  have h1 : HasFDerivAt phi (fderiv ℝ phi (p 3)) (p 3) := ((hd.differentiable le_rfl) (p 3)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Point => q 3) (ContinuousLinearMap.proj 3 : Point →L[ℝ] ℝ) p :=
    hasFDerivAt_apply 3 p
  exact h1.comp p h2

/-- (b) C^1 witness lemma. -/
theorem mem_HmuSW_of_C1 (r : ℝ → ℝ) (hr0 : ∀ y : ℝ, 0 < y → y < 4 → 0 < r y)
    (hr4 : ∀ y : ℝ, 0 ≤ y → y ≤ 4 → r y ≤ 4) {k : ℕ} {mu : ℝ} (v : MState k)
    (Psi : ℝ → KWA1BackgroundInteraction.State) (hcs : HasCompactSupport Psi) (hd : ContDiff ℝ 1 Psi)
    (Kap : Fin 4 → ℝ → KWA1BackgroundInteraction.State) (hKcs : ∀ i, HasCompactSupport (Kap i))
    (hKd : ∀ i, ContDiff ℝ 1 (Kap i)) (hK : ∀ i, ∀ y : ℝ, 0 < y → y < 4 → Kap i y = kprofW r Psi i y)
    (hlift : DifferentiableOn ℝ (lift k v) Slab)
    (hF : ∀ p ∈ Q0box k, (r (p 3)) ^ (-mu) • T268 k v p = Psi (p 3)) :
    v ∈ HmuSW r k mu := by
  have hev : ∀ p ∈ Q0box k, (fun p : Point => (r (p 3)) ^ (-mu) • T268 k v p) =ᶠ[𝓝 p]
      (fun q : Point => Psi (q 3)) :=
    fun p hp => Filter.eventually_of_mem ((KWMW268Seam.Q0box_open k).mem_nhds hp) fun q hq => hF q hq
  refine ⟨hlift, ?_⟩
  simp only [HmuGW, Set.mem_setOf_eq]
  refine ⟨fun p hp => ?_, ?_⟩
  · have ha : DifferentiableAt ℝ (fun q : Point => q 3) p := differentiableAt_apply 3 p
    have hh : DifferentiableAt ℝ (fun q : Point => Psi (q 3)) p :=
      DifferentiableAt.comp (g := Psi) (f := fun q : Point => q 3) p ((hd.differentiable le_rfl) (p 3)) ha
    exact hh.differentiableWithinAt.congr (fun q hq => hF q hq) (hF p hp)
  obtain ⟨C0, hC0, hC0b⟩ := c0_of_profileW r hr0 hr4 k Psi hcs hd
  choose Ci hCi0 hCib using fun i : Fin 4 => c0_of_profileW r hr0 hr4 k (Kap i) (hKcs i) (hKd i)
  have hsum : ∀ i, Ci i ≤ ∑ j, Ci j := fun i =>
    Finset.single_le_sum (fun j _ => hCi0 j) (Finset.mem_univ i)
  have hS : 0 ≤ ∑ j, Ci j := Finset.sum_nonneg fun j _ => hCi0 j
  refine ⟨C0 + ∑ j, Ci j, by linarith, hC0b _ (by linarith) _ hF, fun i => hCib i _ (by linarith [hsum i]) _ ?_⟩
  intro p hp
  rw [hK i _ hp.2.1 hp.2.2, (hev p hp).fderiv_eq, (prof_hasFDeriv Psi hd p).fderiv]
  rfl

/-! ## (c) Kset rows on the primed carrier -/

noncomputable def Jy1 (y : ℝ) : ℝ :=
  ‖G y‖ ^ 2 + ∑ axis : Fin 4, ‖rS1 y • ((Pi.single axis (1 : ℝ) : Point) 3 • G' y)‖ ^ 2

theorem Jy1_cont : Continuous Jy1 :=
  (G_cont.norm.pow 2).add (continuous_finset_sum _ fun _ _ =>
    (((rS1_contDiff (n := 0)).continuous.smul (continuous_const.smul G'_cont)).norm.pow 2))

theorem jet1_eq (k : ℕ) {p : Point} (hp : p ∈ Q0box k) : scaledJetW rS1 (T268 k (u2 k)) p = Jy1 (p 3) := by
  unfold scaledJetW
  have h3 : HasFDerivAt (fun q : Point => q 3) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) p :=
    hasFDerivAt_apply 3 p
  have hF := HasFDerivAt.comp (g := G) p (G_hasDeriv (p 3)).hasFDerivAt h3
  rw [T_u2 k hp, (T_u2_ev k hp).fderiv_eq,
    show (fun q : Point => G (q 3)) = G ∘ (fun q : Point => q 3) from rfl, hF.fderiv]
  rfl

theorem u2_XlamS1 (k : ℕ) {lam : ℝ} (hlam : lam ≤ -1/2) : u2 k ∈ XlamS1 k lam := by
  refine ⟨u2_lift_diff k, u2_DomT k, ?_⟩
  set e : ℝ := -2 * lam - 1
  have he : 0 ≤ e := by simp only [e]; linarith
  obtain ⟨BJ, hBJ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_bound_of_continuousOn Jy1_cont.continuousOn
  set M : ℝ := (4 : ℝ) ^ e * |BJ|
  have hbound : ∀ p ∈ Q0box k,
      ENNReal.ofReal (weightedDensityW rS1 lam (T268 k (u2 k)) p) ≤ ENNReal.ofReal M := by
    intro p hp
    apply ENNReal.ofReal_le_ofReal
    unfold weightedDensityW
    rw [jet1_eq k hp]
    have hy := Q0box_y hp
    have hJ0 : 0 ≤ Jy1 (p 3) := by unfold Jy1; positivity
    have hJ : Jy1 (p 3) ≤ |BJ| := by
      have := hBJ _ hy; rw [Real.norm_eq_abs, abs_of_nonneg hJ0] at this; exact this.trans (le_abs_self _)
    have hr0 : 0 ≤ rS1 (p 3) := (rS1_pos hp.2.1).le
    have hw : rS1 (p 3) ^ e ≤ (4 : ℝ) ^ e := Real.rpow_le_rpow hr0 (rS1_le4 hy.1 hy.2) he
    exact mul_le_mul hw hJ hJ0 (by positivity)
  calc ∫⁻ p in Q0box k, ENNReal.ofReal (weightedDensityW rS1 lam (T268 k (u2 k)) p)
      ≤ ∫⁻ _ in Q0box k, ENNReal.ofReal M := setLIntegral_mono' (Q0box_open k).measurableSet hbound
    _ = ENNReal.ofReal M * volume (Q0box k) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (KWMW272X.Q0box_vol k)

/-- (c) `u2 ∈ KsetS1 k (PhysLm0 k) lam` for `lam ≤ -1/2`. -/
theorem u2_KsetS1 (k : ℕ) {lam : ℝ} (hlam : lam ≤ -1/2) : u2 k ∈ KsetS1 k (PhysLm0 k) lam :=
  ⟨u2_XlamS1 k hlam, PhysLm0_u2 k⟩

/-! ## (c) HmuS1 from the scalar profile datum -/

/-- The constant direction of `G`: `G y = y^2 • wG`. -/
noncomputable def wG : KWA1BackgroundInteraction.State := (KWA4NahmTau.standardTriad, 0)

theorem G_eq (y : ℝ) : G y = (y ^ 2) • wG := by
  simp [G, wG, Prod.smul_mk]

theorem u2_HmuS1_of_prof (k : ℕ) {mu : ℝ} (hP : U2Prof mu) : u2 k ∈ HmuS1 k mu := by
  obtain ⟨S, T, hScs, hSd, hTcs, hTd, hSe, hTe⟩ := hP
  refine mem_HmuSW_of_C1 rS1 rS1_hr0 (fun _ h0 h4 => rS1_le4 h0 h4) (u2 k) (fun y => S y • wG)
    hScs.smul_right (hSd.smul contDiff_const)
    (fun i y => (((Pi.single i (1:ℝ) : Point) 3) * T y) • wG)
    (fun i => (hTcs.mul_left).smul_right) (fun i => (contDiff_const.mul hTd).smul contDiff_const)
    ?_ (u2_lift_diff k) ?_
  · intro i y h0 h4
    have hSy : DifferentiableAt ℝ S y := hSd.differentiable le_rfl y
    simp only [kprofW]
    have hfd : ∀ c : ℝ, fderiv ℝ (fun y => S y • wG) y c = c • deriv (fun y => S y • wG) y := by
      intro c
      calc fderiv ℝ (fun y => S y • wG) y c = fderiv ℝ (fun y => S y • wG) y (c • (1:ℝ)) := by
            rw [smul_eq_mul, mul_one]
        _ = c • fderiv ℝ (fun y => S y • wG) y 1 := ContinuousLinearMap.map_smul _ _ _
        _ = c • deriv (fun y => S y • wG) y := rfl
    rw [hfd, deriv_smul_const hSy, hTe y h0 h4, smul_smul, smul_smul]
    congr 1; ring
  · intro p hp
    rw [T_u2 k hp, G_eq, smul_smul]
    show _ = S (p 3) • wG
    rw [hSe _ hp.2.1 hp.2.2]

/-- (c) `u2 ∈ HmuS1 k mu` for every `mu ≤ 1` (in particular every `lam < mu < 1`). -/
theorem u2_HmuS1 (k : ℕ) {mu : ℝ} (hmu : mu ≤ 1) : u2 k ∈ HmuS1 k mu :=
  u2_HmuS1_of_prof k (u2Prof_of_le_one hmu)

/-- (c)/(d) Card export: at the card binder `Lm := PhysLm0 k`, the 414 witness `u2` lies in the primed kernel
set and in every primed target `HmuS1 k mu`, `lam < mu < 1`; so `u2` is no counterexample to conjunct (B)
`KsetS1 k (PhysLm0 k) lam ⊆ HmuS1 k mu` (no claim on `MWHypS1` itself). -/
theorem u2_onesided (k : ℕ) {lam : ℝ} (hlam : lam ≤ -1/2) :
    u2 k ∈ KsetS1 k (PhysLm0 k) lam ∧ ∀ mu : ℝ, lam < mu → mu < 1 → u2 k ∈ HmuS1 k mu :=
  ⟨u2_KsetS1 k hlam, fun _ _ h1 => u2_HmuS1 k h1.le⟩

/-- Consumer window `lam = -1 + nu/2`, `nu ∈ (0, 1/4)` (the window of 414 `refute_window`). -/
theorem u2_onesided_window (k : ℕ) {nu : ℝ} (h0 : 0 < nu) (h1 : nu < 1/4) :
    u2 k ∈ KsetS1 k (PhysLm0 k) (-1 + nu/2) ∧
      ∀ mu : ℝ, -1 + nu/2 < mu → mu < 1 → u2 k ∈ HmuS1 k mu :=
  u2_onesided k (by linarith)

end KWOneSidedU2431
