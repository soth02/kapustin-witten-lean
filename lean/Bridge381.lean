import Block362
/-! Job 381 (ORDINARY-L0-PHYS-BRIDGE-Lean): the `KWL0350.L0` / `KWL0321.PhysLm0` bridge and its feed into the
362 Block at `Lm := PhysLm0 k`.
(a) `KWL0350.L0 k := Classical.choose (LinearMap.exists_extend (W149 k))` over `P149 = physicalLinear bg149`
(L0350.lean:104-105, Bg350.lean:17-18); `KWL0321.PhysLm0 k := PhysLm pstdLin k` (LinProof321.lean:40), with
`PhysLm hL k := Classical.choose (LinearMap.exists_extend (physW hL k))` over `Pstd = physicalLinear standardReference`
(Phys321.lean:79-80, Lin321.lean:13-14). `bg149 = (0, f149 (p 3) • standardTriad)`, `standardReference =
(0, (p 3)⁻¹ • standardTriad)`; `f149 y = y⁻¹` for `y < 2` (L0350.lean:128).
(b) Route taken: the bridge on the named sub-domain (points of `DomT k` read at chart points that are off `Q0box k` or
below height 2, `bridge_sub`), then 356 d4 RE-PROVED at `PhysLm0` (`d4_PhysLm0`) through that bridge at 356's own
witness `wL k` and point `m0 k` (height 1). The full-`DomT` bridge is not claimed (controls: operator gap at 7/2).
(c) `row_Phys_P1`: 356 `row_L0_P1` with its D4 conjunct at `PhysLm0 k`; `feed381`: from `P1` and a leaves supplier,
one `k` with box, the 362 Block at `PhysLm0 k` and D4 at `PhysLm0 k`; `hORD_L0_block_phys`: 362 `hORD_L0_block`
routed through `row_Phys_P1`. -/
noncomputable section
open Set

namespace KWBridge381
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0321 KWL0350 KWC1356

/-- 321's interior point `(0,0,0,1)` is below height 2. -/
theorem ip_lo : KWA1CoefficientControls.interiorPoint 3 < 2 := by
  simp [KWA1CoefficientControls.interiorPoint]

/-- **(b) The bridge on the named sub-domain**: on `DomT k`, at every chart point that is off `Q0box k` or below
height 2, `KWL0350.L0 k u m = PhysLm0 k u m` (extends 350 `L0_eq_PhysLm0_lo` to the off-cube points). -/
theorem bridge_sub (k : ℕ) {u : MState k} (hu : u ∈ DomT k) (m : MPt k)
    (hm : chart k m ∈ Q0box k → chart k m 3 < 2) : L0 k u m = PhysLm0 k u m := by
  rw [L0_eq k hu, show PhysLm0 k = PhysLm pstdLin k from rfl, PhysLm_eq pstdLin k hu]
  unfold phys149 physT
  split_ifs with h
  · exact P149_eq_Pstd _ _ (hm h)
  · rfl

/-- **First test**: pointwise equality at one explicit `u = wL k ∈ DomT k` and `m = m0 k`, value `1`
(gauge row 7, component 2) for both operators. -/
theorem first_bridge_wL_m0 (k : ℕ) : L0 k (wL k) (m0 k) = PhysLm0 k (wL k) (m0 k) :=
  bridge_sub k (wL_in_XlamS k 0).2.1 (m0 k) (fun _ => by rw [chart_m0]; exact ip_lo)

theorem PhysLm0_wL_m0 (k : ℕ) : PhysLm0 k (wL k) (m0 k) 7 2 = 1 := by
  rw [← first_bridge_wL_m0 k]
  exact L0_wL_m0 k

/-- C1 at `PhysLm0` at 356's literal witness. -/
theorem PhysLm0_wL_ne (k : ℕ) : PhysLm0 k (wL k) ≠ 0 := by
  intro h
  have := PhysLm0_wL_m0 k
  rw [h] at this
  simp at this

/-- **356 d4 re-proved at `PhysLm0`** (unconditional, every `k`, every `lam`). -/
theorem d4_PhysLm0 (k : ℕ) (lam : ℝ) : ∃ x ∈ XlamS k lam, PhysLm0 k x ≠ 0 :=
  ⟨wL k, wL_in_XlamS k lam, PhysLm0_wL_ne k⟩

/-- **(c) 356 `row_L0_P1` with its D4 conjunct at `PhysLm0 k`** (box and SeamProp268-at-`L0` unchanged). -/
theorem row_Phys_P1 (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) :
    ∃ k : ℕ, (∀ n < N, Ω n ⊆ Q0box k) ∧
      (∀ (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ), SeamProp268 k (L0 k) Gm lam Ω N) ∧
      ∀ lam : ℝ, ∃ x ∈ XlamS k lam, PhysLm0 k x ≠ 0 := by
  obtain ⟨k, hbox, hseam, -⟩ := row_L0_P1 Qstar hQ Ω N hP1
  exact ⟨k, hbox, hseam, fun lam => d4_PhysLm0 k lam⟩

/-- **(c) The feed**: from `P1` on a compact `Qstar` and a leaves supplier at box-admissible `k`, one `k`, `Gm`,
`cut` with the box, the 362 Block at `PhysLm0 k` (the `hORD_of_L0_ex` antecedent shape) and D4 at `PhysLm0 k`. -/
theorem feed381 (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω)
    (h : ∀ k : ℕ, (∀ n < N, Ω n ⊆ Q0box k) →
      ∃ (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ), KWL0Block362.Leaves362 nu Qstar Ω N k Gm cut) :
    ∃ (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ),
      (∀ n < N, Ω n ⊆ Q0box k) ∧ KWL0321RevR.Block nu Qstar Ω N k Gm cut ∧
      ∀ lam : ℝ, ∃ x ∈ XlamS k lam, PhysLm0 k x ≠ 0 := by
  obtain ⟨k, hbox, -, hd4⟩ := row_Phys_P1 Qstar hQ Ω N hP1
  obtain ⟨Gm, cut, hL⟩ := h k hbox
  exact ⟨k, Gm, cut, hbox, KWL0Block362.block_of_Leaves362 hP1 hL, hd4⟩

/-- 362 `hORD_L0_block` (same hypothesis) with `k` taken from `row_Phys_P1`, i.e. at a `k` where `PhysLm0 k` is
certified nonvacuous on `XlamS`. -/
theorem hORD_L0_block_phys
    (h : ∀ nu : ℝ, 0 < nu → nu < 1/4 → ∀ Qstar : Set KWTargetApproximation.BoundaryPoint,
      IsCompact Qstar → ∀ (Ω : ℕ → Set Point) (N : ℕ), KWFinal233.P1 Qstar Ω → (∀ n, Ω (n + 1) ⊆ Ω n) →
        ∀ k : ℕ, (∀ n < N, Ω n ⊆ Q0box k) →
        ∃ (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ), KWL0Block362.Leaves362 nu Qstar Ω N k Gm cut) :
    ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu :=
  KWL0321RevR.hORD_of_L0_ex (fun nu h0 h1 Qstar hQ Ω N hP1 hP2 => by
    obtain ⟨k, Gm, cut, hbox, hB, -⟩ := feed381 nu Qstar hQ Ω N hP1 (h nu h0 h1 Qstar hQ Ω N hP1 hP2)
    exact ⟨k, Gm, cut, hbox, hB⟩)

end KWBridge381
