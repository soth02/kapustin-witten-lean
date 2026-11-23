import Seam272
/-! Job 369: MW-YLAM-CARRIER-Lean (MISS-YLAM of review 320).
`Y_λ = r^(λ-1/2) L²(M)` on `MSource k`, realized through the 268 chart `TV` on `Q0box k` (the same
fundamental-domain reading as `Xlam`, 272 F3). Membership: `∫⁻_{Q0box} r^(1-2λ) ‖TV f‖² < ⊤`, i.e. the 284
`Ylam` recipe (`r^(-2λ-1)`, 284 REVIEW.md:17) with the weight fixed to `r^(λ-1/2)`. The weighted norm is the
`L²(Q0box)` norm of `r^(1/2-λ) • TV f`, as a `MemLp` predicate. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Classical

namespace KWYlam369
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268

/-- The source value type (`Fin 8 → Vec`). -/
abbrev Val : Type := KWAlignedAugmentedSource.Value

/-- Realized source field on `Point` (268 `TV`, zero off the chart cube). -/
noncomputable def TS (k : ℕ) : MSource k →ₗ[ℝ] (Point → Val) := TV k Val

/-- `Y_λ` density `r^(1-2λ) ‖f‖²`: `f = r^(λ-1/2) g` with `g ∈ L²` iff its integral is finite. -/
noncomputable def ylamDensity (lam : ℝ) (f : Point → Val) (p : Point) : ℝ :=
  rS (p 3) ^ (1 - 2 * lam) * ‖f p‖ ^ 2

/-- MISS-YLAM: `Y_λ = r^(λ-1/2) L²(M)` as a set of sources. -/
noncomputable def YlamS (k : ℕ) (lam : ℝ) : Set (MSource k) :=
  {f | ∫⁻ p in Q0box k, ENNReal.ofReal (ylamDensity lam (TS k f) p) < ⊤}

/-- Weighted field `r^(1/2-λ) • TV f`; `Y_λ`'s norm is its `L²(Q0box)` norm. -/
noncomputable def ylamW (k : ℕ) (lam : ℝ) (f : MSource k) : Point → Val :=
  fun p => rS (p 3) ^ (1/2 - lam) • TS k f p

/-- MemLp-style membership: the weighted field is in `L²(Q0box)`. -/
def YlamMemLp (k : ℕ) (lam : ℝ) (f : MSource k) : Prop :=
  MemLp (ylamW k lam f) 2 (volume.restrict (Q0box k))

/-- The weighted `L²` norm of `Y_λ`. -/
noncomputable def ylamNorm (k : ℕ) (lam : ℝ) (f : MSource k) : ℝ :=
  (eLpNorm (ylamW k lam f) 2 (volume.restrict (Q0box k))).toReal

/-- The 284 recipe (`Controls284.lean:64`, quoted in 284 REVIEW.md:17) on sources: `r^(λ+1/2) L²`. -/
noncomputable def Ylam284R (k : ℕ) (lam : ℝ) : Set (MSource k) :=
  {f | ∫⁻ p in Q0box k, ENNReal.ofReal (rS (p 3) ^ (-2 * lam - 1) * ‖TS k f p‖ ^ 2) < ⊤}

/-- MW (5.10) codomain claim on this carrier: `L` maps the seam-aware `X_λ` into `Y_λ` (stated only). -/
def Codomain510 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) : Prop :=
  ∀ u ∈ KWMW272.XlamS k lam, Lm u ∈ YlamS k lam

/-! ## Basic facts -/

theorem measurableSet_Q0box (k : ℕ) : MeasurableSet (Q0box k) := (KWMW268Seam.Q0box_open k).measurableSet

theorem Q0box_bdd (k : ℕ) : Bornology.IsBounded (Q0box k) := by
  refine (Metric.isBounded_Icc (fun _ : Fin 4 => -(a k) - 4) (fun _ => a k + 4)).subset ?_
  intro p hp
  obtain ⟨hq, h0, h4⟩ := hp
  have ha := a_pos k
  have c : ∀ i : Fin 4, (∃ j : Fin 3, i = Fin.castSucc j) ∨ i = 3 := by decide
  have key : ∀ i : Fin 4, -(a k) - 4 ≤ p i ∧ p i ≤ a k + 4 := by
    intro i
    rcases c i with ⟨j, rfl⟩ | rfl
    · have := hq j; constructor <;> linarith [this.1, this.2]
    · constructor <;> linarith
  exact ⟨fun i => (key i).1, fun i => (key i).2⟩

theorem Q0box_lt_top (k : ℕ) : volume (Q0box k) < ⊤ := (Q0box_bdd k).measure_lt_top

theorem rS_le_four {y : ℝ} (h0 : 0 ≤ y) (h4 : y ≤ 4) : rS y ≤ 4 := by
  have s0 := Real.smoothTransition.nonneg (y - 2)
  have s1 := Real.smoothTransition.le_one (y - 2)
  unfold rS; nlinarith

theorem TS_apply {k : ℕ} (f : MSource k) {p : Point} (hp : p ∈ Q0box k) :
    TS k f p = f (proj k p (Q0box_y hp)) := by
  simp only [TS, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp]

theorem zero_mem_YlamS (k : ℕ) (lam : ℝ) : (0 : MSource k) ∈ YlamS k lam := by
  show ∫⁻ p in Q0box k, ENNReal.ofReal (ylamDensity lam (TS k 0) p) < ⊤
  simp [ylamDensity]

/-! ## C2: a nonzero element (height band `1 ≤ y ≤ 2`, all tangential values) -/

theorem val_nontrivial : ∃ v : Val, v ≠ 0 := exists_ne 0

/-- A fixed nonzero source value. -/
noncomputable def e0 : Val := val_nontrivial.choose

theorem e0_ne : e0 ≠ 0 := val_nontrivial.choose_spec

/-- Witness: `e0` on the height band `[1,2]`, zero elsewhere. -/
noncomputable def fW (k : ℕ) : MSource k := fun m => if (m.2 : ℝ) ∈ Icc (1:ℝ) 2 then e0 else 0

theorem dens_fW_le (k : ℕ) (lam : ℝ) (p : Point) :
    ylamDensity lam (TS k (fW k)) p ≤ 2 ^ |1 - 2 * lam| * ‖e0‖ ^ 2 := by
  unfold ylamDensity
  by_cases h : p ∈ Q0box k
  · rw [TS_apply _ h]
    by_cases hy : p 3 ∈ Icc (1:ℝ) 2
    · have hv : fW k (proj k p (Q0box_y h)) = e0 := by simp [fW, proj, hy]
      rw [hv, rS_lo hy.2]
      have h1 : p 3 ^ (1 - 2 * lam) ≤ p 3 ^ |1 - 2 * lam| :=
        Real.rpow_le_rpow_of_exponent_le hy.1 (le_abs_self _)
      have h2 : p 3 ^ |1 - 2 * lam| ≤ 2 ^ |1 - 2 * lam| :=
        Real.rpow_le_rpow (by linarith [hy.1]) hy.2 (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    · have hv : fW k (proj k p (Q0box_y h)) = 0 := by simp [fW, proj, hy]
      rw [hv]; simp; positivity
  · rw [show TS k (fW k) p = 0 from TV_off k _ h]; simp; positivity

/-- First test: the band witness lies in `Y_λ` for every `k`, `λ`. -/
theorem fW_mem (k : ℕ) (lam : ℝ) : fW k ∈ YlamS k lam := by
  show ∫⁻ p in Q0box k, ENNReal.ofReal (ylamDensity lam (TS k (fW k)) p) < ⊤
  calc _ ≤ ∫⁻ _ in Q0box k, ENNReal.ofReal (2 ^ |1 - 2 * lam| * ‖e0‖ ^ 2) :=
        lintegral_mono fun p => ENNReal.ofReal_le_ofReal (dens_fW_le k lam p)
    _ = ENNReal.ofReal (2 ^ |1 - 2 * lam| * ‖e0‖ ^ 2) * volume (Q0box k) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Q0box_lt_top k)

/-- The point `(0, y = 3/2)` of `M`. -/
noncomputable def m0 (k : ℕ) : MPt k := (fun _ => 0, ⟨3/2, by norm_num, by norm_num⟩)

theorem fW_ne (k : ℕ) : fW k ≠ 0 := by
  intro h
  have := congrFun h (m0 k)
  simp only [fW, m0, Pi.zero_apply] at this
  rw [if_pos (by norm_num)] at this
  exact e0_ne this

theorem YlamS_nonzero (k : ℕ) (lam : ℝ) : ∃ f ∈ YlamS k lam, f ≠ 0 := ⟨fW k, fW_mem k lam, fW_ne k⟩

end KWYlam369
