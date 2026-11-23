import L0284
/-! Job 284 controls. (C1) `L0` at the 272 witness `wX` is nonzero (compiled); non-universality: `L0` is not
the zero map. (b) is stated as one named mapping Prop `L0MapsProp` into the scaled target carrier
`Ylam = r^(λ+1/2) L²` (read on the chart cube, same weight as `Xlam`). -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology

namespace KWL0284C
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW268Seam KWMW272 KWMW272X KWL0284

/-- The point `(0,0,0) × {y = 1}` of `M`. -/
noncomputable def m1 (k : ℕ) : MPt k := (fun _ => 0, ⟨1, by norm_num, by norm_num⟩)

theorem chart_m1_3 (k : ℕ) : chart k (m1 k) 3 = 1 := by
  unfold chart; rw [dif_neg (by decide)]; rfl

theorem lift_wX_near (k : ℕ) {q : Point} (hq : q 3 ∈ Ioo (19/20 : ℝ) (21/20)) : lift k (wX k) q = s0 := by
  have hI : q 3 ∈ Icc (0:ℝ) 4 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  simp only [lift, dif_pos hI]
  show hy (q 3) = s0
  have hb : b1 (q 3) = 1 := b1.one_of_mem_closedBall (by
    rw [Real.closedBall_eq_Icc]; show q 3 ∈ Icc (1 - 1/20) (1 + 1/20)
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩)
  simp only [hy, hb, one_smul]

theorem lift_wX_ev (k : ℕ) : lift k (wX k) =ᶠ[𝓝 (chart k (m1 k))] fun _ => s0 := by
  have hopen : IsOpen {q : Point | q 3 ∈ Ioo (19/20 : ℝ) (21/20)} := isOpen_Ioo.preimage (continuous_apply 3)
  have hmem : chart k (m1 k) ∈ {q : Point | q 3 ∈ Ioo (19/20 : ℝ) (21/20)} := by
    show chart k (m1 k) 3 ∈ Ioo (19/20 : ℝ) (21/20); rw [chart_m1_3]; constructor <;> norm_num
  exact Filter.eventually_of_mem (hopen.mem_nhds hmem) fun q hq => lift_wX_near k hq

/-- C1: the value of `L0` on `wX` at `m1` is the zeroth-order coefficient at `s0` (all scaled derivatives vanish). -/
theorem L0_wX_m1 (k : ℕ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) :
    L0 k σ c (wX k) (m1 k) = c s0 := by
  have hD : wX k ∈ Dsub k := XlamS_Dsub k 0 (wX_in_XlamS k 0)
  rw [L0_eq k σ c hD]
  have hS : chart k (m1 k) ∈ Slab := by
    show 0 < chart k (m1 k) 3 ∧ chart k (m1 k) 3 < 4; rw [chart_m1_3]; norm_num
  unfold formAt
  rw [if_pos hS, (lift_wX_ev k).fderiv_eq, fderiv_const, (lift_wX_ev k).eq_of_nhds]
  simp

theorem L0_wX_ne (k : ℕ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) (hc : c s0 ≠ 0) :
    L0 k σ c (wX k) ≠ 0 := fun h => hc (by rw [← L0_wX_m1 k σ c, h]; rfl)

/-- Non-vacuity of the coefficient condition: a zeroth-order coefficient with `c s0 ≠ 0` exists. -/
theorem exists_coeff : ∃ c : St →ₗ[ℝ] Val, c s0 ≠ 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℝ St, φ s0 ≠ 0 := by
    by_contra h; push_neg at h
    exact s0_ne ((Module.forall_dual_apply_eq_zero_iff ℝ s0).mp h)
  obtain ⟨v, hv⟩ := exists_ne (0 : Val)
  exact ⟨φ.smulRight v, by simp [LinearMap.smulRight_apply, smul_ne_zero hφ hv]⟩

/-- (c) for every `k`: some coefficient choice gives `L0 k σ c (wX k) ≠ 0` (any `σ`). -/
theorem L0_wX_nonzero (k : ℕ) (σ : Fin 4 → St →ₗ[ℝ] Val) : ∃ c : St →ₗ[ℝ] Val, L0 k σ c (wX k) ≠ 0 :=
  let ⟨c, hc⟩ := exists_coeff; ⟨c, L0_wX_ne k σ c hc⟩

/-- Non-universality control: with `c s0 ≠ 0`, `L0 k σ c` is not the zero map (a map the record cannot equal). -/
theorem L0_ne_zero_map (k : ℕ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) (hc : c s0 ≠ 0) :
    L0 k σ c ≠ 0 := fun h => L0_wX_ne k σ c hc (by rw [h]; rfl)

/-- Scaled target carrier `r^(λ+1/2) L²` (the image weight of `r·L : X_λ → r·Y_λ`), chart-cube reading. -/
def Ylam (k : ℕ) (lam : ℝ) : Set (MSource k) := {f |
  ∫⁻ p in Q0box k, ENNReal.ofReal (rS (p 3) ^ (-2 * lam - 1) * ‖TV k Val f p‖ ^ 2) < ⊤}

/-- (b) as ONE named mapping Prop (not proved here). -/
def L0MapsProp (k : ℕ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) (lam : ℝ) : Prop :=
  ∀ u ∈ XlamS k lam, L0 k σ c u ∈ Ylam k lam

/-- C2 mutant: the same formula with the scaling `r` dropped (weight `1`). -/
def L0noR (k : ℕ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) : MState k →ₗ[ℝ] MSource k :=
  extendW k (fun _ => 1) σ c

/-- C2 (c)-side: the mutant keeps (c) at `wX` (the derivative-free point `m1`), so (c) does NOT separate it. -/
theorem L0noR_wX_m1 (k : ℕ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) :
    L0noR k σ c (wX k) (m1 k) = c s0 := by
  have hD : wX k ∈ Dsub k := XlamS_Dsub k 0 (wX_in_XlamS k 0)
  rw [L0noR, extendW_eq k _ σ c hD]
  have hS : chart k (m1 k) ∈ Slab := by
    show 0 < chart k (m1 k) 3 ∧ chart k (m1 k) 3 < 4; rw [chart_m1_3]; norm_num
  show formAt (fun _ => (1:ℝ)) σ c (lift k (wX k)) (chart k (m1 k)) = c s0
  unfold formAt
  rw [if_pos hS, (lift_wX_ev k).fderiv_eq, fderiv_const, (lift_wX_ev k).eq_of_nhds]
  simp

end KWL0284C
