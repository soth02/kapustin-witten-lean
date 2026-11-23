import L0350
/-! Job 350 controls and consumer tie-in.
* `seam_L0`: SeamProp268 at `L0` under 306's `InCore306` plus the guard that every `Ω n` lies below height 2
  (where 149 (a) makes the 149 operator equal to `Pstd`, the operator `SeamProp` is stated with).
* C2 (mutant dropping the scaling `r`): background with `f := r'` (no division by `r`) differs from `bg149`.
* C1 reduction: `L0 k (wX k) ≠ 0` follows from one named pointwise Prop `C1At350` at the 272 witness. -/
noncomputable section
open Set Filter
open scoped Classical Topology

namespace KWL0350
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0321

theorem P149_local (v w : Correction) (p : Point) (h : correctionValue v =ᶠ[𝓝 p] correctionValue w)
    (hw : DifferentiableAt ℝ (correctionValue w) p) : P149 v p = P149 w p := by
  have h1 : v.1 =ᶠ[𝓝 p] w.1 := h.mono fun q hq => congrArg Prod.fst hq
  have h2 : v.2 =ᶠ[𝓝 p] w.2 := h.mono fun q hq => congrArg Prod.snd hq
  have hw1 : DifferentiableAt ℝ w.1 p := hw.fst
  have hw2 : DifferentiableAt ℝ w.2 p := hw.snd
  have hv1 := hw1.congr_of_eventuallyEq h1
  have hv2 := hw2.congr_of_eventuallyEq h2
  have hd1 : KWStaticKWReconstruction.derivatives v.1 p = KWStaticKWReconstruction.derivatives w.1 p := by
    funext axis
    rw [← KWA1PullbackJets.fderiv_coordinate v.1 p hv1, ← KWA1PullbackJets.fderiv_coordinate w.1 p hw1,
      h1.fderiv_eq]
  have hd2 : KWStaticKWReconstruction.derivatives v.2 p = KWStaticKWReconstruction.derivatives w.2 p := by
    funext axis
    rw [← KWA1PullbackJets.fderiv_coordinate v.2 p hv2, ← KWA1PullbackJets.fderiv_coordinate w.2 p hw2,
      h2.fderiv_eq]
  simp only [P149, KWA1Operator.physicalLinear, hd1, hd2, h1.eq_of_nhds, h2.eq_of_nhds]

theorem P149_zero (p : Point) : P149 0 p = 0 := by
  have := p149Lin.2 0 0 p (by show DifferentiableAt ℝ (fun _ => 0) p; exact differentiableAt_const _)
    (by show DifferentiableAt ℝ (fun _ => 0) p; exact differentiableAt_const _)
  simpa using this

/-- Guard: every `Ω n` (n < N) lies below height 2. -/
def Below2 (Ω : ℕ → Set Point) (N : ℕ) : Prop := ∀ n < N, ∀ p ∈ Ω n, p 3 < 2

/-- **SeamProp268 at the concrete `L0`** (every `k`, `Gm`, `lam`) under `InCore306` and `Below2`. -/
theorem seam_L0 (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ)
    (hC : InCore306 k Ω N) (hB : Below2 Ω N) : SeamProp268 k (L0 k) Gm lam Ω N := by
  intro n hn w hw
  obtain ⟨hcl, hsub⟩ := hC n hn
  have hmem := ext_mem_DomT k hw.1
  funext m
  show extS268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (Pstd w)) m =
    L0 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w))) m
  rw [L0_eq k hmem]
  have hE : ∀ q ∈ Q0box k, T268 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w))) =ᶠ[𝓝 q]
      correctionValue w := fun q hq => T_ext_ev k w hq
  simp only [KWReal196.cutR, LinearMap.coe_mk, AddHom.coe_mk, one_smul] at hE
  simp only [extS268, extV, LinearMap.comp_apply, LinearMap.funLeft_apply, KWReal196.cutR, LinearMap.coe_mk,
    AddHom.coe_mk, one_smul, phys149]
  by_cases hq : chart k m ∈ Q0box k
  · have hh : chart k m ∈ halfSpace := hq.2.1
    simp only [if_pos hh, if_pos hq]
    rw [P149_local _ _ _ (hE _ hq) (cv_diff hw.1 hh)]
    by_cases hΩ : chart k m ∈ Ω n
    · exact (P149_eq_Pstd w _ (hB n hn _ hΩ)).symm
    · have hev : correctionValue w =ᶠ[𝓝 (chart k m)] correctionValue (0 : Correction) := by
        filter_upwards [hcl.isOpen_compl.mem_nhds hΩ, halfSpace_open.mem_nhds hh] with q h1 h2
        rw [hw.2.1 q h2 h1]; rfl
      have hz0 : DifferentiableAt ℝ (correctionValue (0 : Correction)) (chart k m) := by
        show DifferentiableAt ℝ (fun _ => (0 : KWA1BackgroundInteraction.State)) _
        exact differentiableAt_const _
      rw [Pstd_local w 0 _ hev hz0, P149_local w 0 _ hev hz0, Pstd_zero pstdLin, P149_zero]
  · simp only [if_neg hq]
    by_cases hh : chart k m ∈ halfSpace
    · simp only [if_pos hh]
      have hnot : chart k m ∉ Ω n := fun h => hq (hsub ⟨h, hh⟩)
      have hev : correctionValue w =ᶠ[𝓝 (chart k m)] correctionValue (0 : Correction) := by
        filter_upwards [hcl.isOpen_compl.mem_nhds hnot, halfSpace_open.mem_nhds hh] with q h1 h2
        rw [hw.2.1 q h2 h1]; rfl
      have hz0 : DifferentiableAt ℝ (correctionValue (0 : Correction)) (chart k m) := by
        show DifferentiableAt ℝ (fun _ => (0 : KWA1BackgroundInteraction.State)) _
        exact differentiableAt_const _
      rw [Pstd_local w 0 _ hev hz0]
      exact Pstd_zero pstdLin _
    · simp [hh]

/-! ## C2: mutant dropping the scaling `r` (f := r' instead of r'/r). -/

def fMut (y : ℝ) : ℝ := deriv rS y
def bgMut : Correction := (0, fun p i => fMut (p 3) • KWA4NahmTau.standardTriad i)

theorem deriv_rS_lo {y : ℝ} (hy : y < 2) : deriv rS y = 1 := by
  have hev : rS =ᶠ[𝓝 y] (fun x => x) :=
    Filter.eventually_of_mem (Iio_mem_nhds hy) fun x hx => rS_lo (le_of_lt hx)
  rw [hev.deriv_eq, deriv_id'']

/-- C2 (compiled): at height `1/2` the mutant background differs from the 149 background (`1 ≠ 2`). -/
theorem c2_bg_ne (p : Point) (hp : p 3 = 1/2) : bgMut.2 p ≠ bg149.2 p := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp only [bgMut, bg149, fMut, f149, hp, deriv_rS_lo (by norm_num : (1/2 : ℝ) < 2),
    rS_lo (by norm_num : (1/2 : ℝ) ≤ 2)] at h0
  simp [KWA4NahmTau.standardTriad] at h0

/-! ## C1 reduction at the 272 witness `wX` (discharges 330 D4 given `C1At350`). -/

/-- Named pointwise Prop: the 149 operator of the realized 272 witness is nonzero at some chart-cube point. -/
def C1At350 (k : ℕ) : Prop :=
  ∃ m : MPt k, chart k m ∈ Q0box k ∧
    KWA1Operator.physicalLinear bg149 (corrOf (T268 k (KWMW272X.wX k))) (chart k m) ≠ 0

theorem c1_of_C1At (k : ℕ) (h : C1At350 k) : L0 k (KWMW272X.wX k) ≠ 0 := by
  obtain ⟨m, hq, hne⟩ := h
  intro h0
  apply hne
  rw [← hL0_row k 0 (KWMW272X.wX_in_XlamS k 0) m hq, h0]
  rfl

/-- 330 D4 form: some element of `XlamS` has nonzero `L0`-image, given `C1At350`. -/
theorem d4_of_C1At (k : ℕ) (lam : ℝ) (h : C1At350 k) : ∃ x ∈ XlamS k lam, L0 k x ≠ 0 :=
  ⟨KWMW272X.wX k, KWMW272X.wX_in_XlamS k lam, c1_of_C1At k h⟩

/-! ## Operator non-triviality (NOT the D4 witness: `uC ∉ XlamS`, 306 D3). -/

open KWL0284 in
/-- `L0 k` is not the zero map: at the chart preimage of `(0,0,0,1)` (height 1 < 2) it agrees with `PhysLm0`,
whose gauge-row component there is `1` (321 `KWL0321C.c2_value`). -/
theorem L0_uC_ne_zero (k : ℕ) : L0 k (KWL0321C.uC k) ≠ 0 := by
  intro h
  have hm : chart k (proj k _ (Q0box_y (KWL0321C.ip_mem k))) 3 < 2 := by
    rw [KWMW268N.chart_proj k (KWL0321C.ip_mem k)]
    simp [KWA1CoefficientControls.interiorPoint]
  have e := L0_eq_PhysLm0_lo k (KWL0321C.uC_mem k) _ hm
  rw [h] at e
  have hv : PhysLm0 k (KWL0321C.uC k) (proj k _ (Q0box_y (KWL0321C.ip_mem k))) 7 0 = 1 :=
    KWL0321C.c2_value pstdLin k
  rw [← e] at hv
  simp at hv

end KWL0350
