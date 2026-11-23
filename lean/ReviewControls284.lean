import Controls284
/-! Review 284 (review-owned, not part of the submission).
RC1 coefficient-template control: with zero coefficients `L0` vanishes on `Dsub k`, so the seam-aware
kernel carrier `KsetS k (L0 k 0 0) λ` is all of `XlamS k λ`; the "concrete" operator is fixed only once
`σ`, `c` are fixed. (Off `Dsub k` the value is a choice and is not claimed.)
RC2 scaling control at the formula level: at the height-linear field `uY = y • s0` and a point at
height `7/2` (where `rS = 1/2`), `L0` and the r-dropped mutant `L0noR` differ whenever `σ 3 s0 ≠ 0`,
so the weight `rS` is load-bearing in the definition. This is not a (b) failure of the mutant. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology

namespace KWL0284R
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW268Seam KWMW272 KWMW272X KWL0284 KWL0284C

theorem L0_zero_coeff_on_Dsub (k : ℕ) {u : MState k} (hu : u ∈ Dsub k) :
    L0 k (fun _ => 0) 0 u = 0 := by
  funext m
  rw [L0_eq k _ _ hu]
  unfold formAt
  split_ifs <;> simp

theorem KsetS_zero_coeff (k : ℕ) (lam : ℝ) : KsetS k (L0 k (fun _ => 0) 0) lam = XlamS k lam := by
  ext u
  exact ⟨fun h => h.1, fun h => ⟨h, L0_zero_coeff_on_Dsub k (XlamS_Dsub k lam h)⟩⟩

/-- Height-linear field `y • s0`. -/
noncomputable def uY (k : ℕ) : MState k := fun m => (m.2 : ℝ) • s0

theorem lift_uY_ev (k : ℕ) {p : Point} (hp : p ∈ Slab) :
    lift k (uY k) =ᶠ[𝓝 p] fun q : Point => q 3 • s0 := by
  refine Filter.eventually_of_mem (Slab_open.mem_nhds hp) fun q hq => ?_
  have hI : q 3 ∈ Icc (0:ℝ) 4 := ⟨hq.1.le, hq.2.le⟩
  simp only [lift, dif_pos hI]
  rfl

theorem hasFDeriv_y (p : Point) :
    HasFDerivAt (fun q : Point => q 3 • s0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).smulRight s0) p :=
  (hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) p).smul_const s0

theorem uY_Dsub (k : ℕ) : uY k ∈ Dsub k := fun p hp =>
  ((hasFDeriv_y p).differentiableAt.congr_of_eventuallyEq (lift_uY_ev k hp)).differentiableWithinAt

/-- The point `(0,0,0) × {y = 7/2}`. -/
noncomputable def m35 (k : ℕ) : MPt k := (fun _ => 0, ⟨7/2, by norm_num, by norm_num⟩)

theorem chart_m35_3 (k : ℕ) : chart k (m35 k) 3 = 7/2 := by
  unfold chart; rw [dif_neg (by decide)]; rfl

theorem m35_Slab (k : ℕ) : chart k (m35 k) ∈ Slab := by
  show 0 < chart k (m35 k) 3 ∧ chart k (m35 k) 3 < 4; rw [chart_m35_3]; norm_num

theorem formAt_uY (k : ℕ) (w : ℝ → ℝ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) :
    formAt w σ c (lift k (uY k)) (chart k (m35 k)) = σ 3 (w (7/2) • s0) + c ((7/2 : ℝ) • s0) := by
  have hS := m35_Slab k
  have hev := lift_uY_ev k hS
  unfold formAt
  rw [if_pos hS, hev.fderiv_eq, (hasFDeriv_y _).fderiv, hev.eq_of_nhds, chart_m35_3]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single (3 : Fin 4)]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem rS_35 : rS (7/2) = 1/2 := by rw [rS_hi (by norm_num)]; norm_num

theorem L0_uY (k : ℕ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) :
    L0 k σ c (uY k) (m35 k) = (1/2 : ℝ) • σ 3 s0 + c ((7/2 : ℝ) • s0) := by
  rw [L0_eq k σ c (uY_Dsub k), formAt_uY, rS_35, map_smul]

theorem L0noR_uY (k : ℕ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) :
    L0noR k σ c (uY k) (m35 k) = σ 3 s0 + c ((7/2 : ℝ) • s0) := by
  rw [L0noR, extendW_eq k _ σ c (uY_Dsub k)]
  show formAt (fun _ => (1:ℝ)) σ c (lift k (uY k)) (chart k (m35 k)) = _
  rw [formAt_uY, one_smul]

/-- RC2: dropping `r` changes the operator at a field of `Dsub` whenever `σ 3 s0 ≠ 0`. -/
theorem L0_ne_L0noR (k : ℕ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) (h : σ 3 s0 ≠ 0) :
    L0 k σ c (uY k) ≠ L0noR k σ c (uY k) := by
  intro e
  have := congrFun e (m35 k)
  rw [L0_uY, L0noR_uY, add_left_inj] at this
  apply h
  have h2 : (1/2 : ℝ) • σ 3 s0 - σ 3 s0 = 0 := sub_eq_zero.mpr this
  have h3 : (1/2 : ℝ) • σ 3 s0 - σ 3 s0 = (-(1/2 : ℝ)) • σ 3 s0 := by
    rw [neg_smul, sub_eq_add_neg, ← sub_eq_add_neg]; module
  rw [h3] at h2
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

end KWL0284R
