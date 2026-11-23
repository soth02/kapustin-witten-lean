import Log348
import Seam340R

/-!
# Job 348: `HiggsAtoms` / `ConnAtoms` derived from the Lean form of 081 (18), joined to `multBound_of_atoms_335`

Lean hypothesis form of 081 (18) (review 340 amendment (a)): on the strip, `|h0| + y |∂ⱼ h0| ≤ ε` for every
coordinate direction `j` (implied by `|h0| + y ‖∇h0‖ ≤ ε` for the Euclidean norm), with `h0 := U - log (y|P|)`
concrete (`KWHEntAtoms348.h0`), `P ≠ 0`, and differentiable coordinate slices of `U`, `Pr`, `Pi` (`Reg081`).
`lP := ∇ log|P|` is concrete (`KWHEntAtoms348.lP`); `G` bounds `|lP|` on the strip (`GradBound`).
The θ-branch and `|g| ≤ L` clauses are 286 R2 (HTheta) content and stay hypotheses (`ThetaBranch`, `GBound`).
No `maxHeartbeats` option.
-/

set_option autoImplicit false

noncomputable section

namespace KWHEntAtoms348

open KWA3StaticSlices

/-- Regularity guard: `P ≠ 0` and differentiable coordinate slices of `U`, `Pr`, `Pi` at each strip point. -/
def Reg081 (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ) : Prop :=
  ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD, 0 < Pabs d (insertTime 0 z) ∧ ∀ j : Fin 3,
    DifferentiableAt ℝ (KWStaticKWDerivatives.slice (KWTargetApproximation.U d) (insertTime 0 z) j.succ)
      (insertTime 0 z j.succ) ∧
    DifferentiableAt ℝ (KWStaticKWDerivatives.slice (KWTargetApproximation.Pr d) (insertTime 0 z) j.succ)
      (insertTime 0 z j.succ) ∧
    DifferentiableAt ℝ (KWStaticKWDerivatives.slice (KWTargetApproximation.Pi d) (insertTime 0 z) j.succ)
      (insertTime 0 z j.succ)

/-- Lean hypothesis form of 081 (18) on the strip (componentwise gradient). -/
def H081 (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD ε : ℝ) : Prop :=
  ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD, ∀ j : Fin 3, |h0 d z| + z 2 * |gH0 d z j| ≤ ε

/-- `G` bounds `|∇ log|P||` on the strip (with `G := sup_{cl D} |∇ log|P||`, as `|P|` is `y`-independent). -/
def GradBound (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD G : ℝ) : Prop :=
  ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD, ∀ j : Fin 3, |lP d z j| ≤ G

/-- 286 R2 content: `θ` is a branch of `arg P` on the strip. -/
def ThetaBranch (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ) (θ : SpatialPoint → ℝ) : Prop :=
  ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD,
    Real.cos (θ z) * Real.sqrt (KWHEntAtoms340.pR d z ^ 2 + KWHEntAtoms340.pI d z ^ 2) = KWHEntAtoms340.pR d z ∧
    Real.sin (θ z) * Real.sqrt (KWHEntAtoms340.pR d z ^ 2 + KWHEntAtoms340.pI d z ^ 2) = KWHEntAtoms340.pI d z

/-- 286 R2 content: `|g| ≤ L` on the strip (`g` the `∇θ` slot). -/
def GBound (D : Set (ℝ × ℝ)) (dD : ℝ) (g : SpatialPoint → Fin 4 → ℝ) (L : ℝ) : Prop :=
  ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD, ∀ l, |g z l| ≤ L

theorem strip_y {D : Set (ℝ × ℝ)} {dD : ℝ} {z : SpatialPoint}
    (hz : z ∈ KWEnergyStepC3S11Lean245.strip D dD) : 0 < z 2 := hz.2.1

/-- Scale step: `y |x| ≤ ε` gives `|x| ≤ ε / y`. -/
theorem atom_scale (x y ε h : ℝ) (hy : 0 < y) (hb : |h| + y * |x| ≤ ε) : |x| ≤ ε / y := by
  rw [le_div_iff₀ hy]
  have := abs_nonneg h
  nlinarith [abs_nonneg x]

/-- Row: the Higgs `e^{-h0}` clause from the definition of `h0` (`y |P| > 0`). -/
theorem higgs_exp_row (d : KWTargetApproximation.Data) (z : SpatialPoint) (hy : 0 < z 2)
    (hP : 0 < Pabs d (insertTime 0 z)) :
    KWHEntAtoms340.hU d z * Real.sqrt (KWHEntAtoms340.pR d z ^ 2 + KWHEntAtoms340.pI d z ^ 2) * z 2 =
      Real.exp (-h0 d z) := by
  have hpos : 0 < z 2 * Pabs d (insertTime 0 z) := mul_pos hy hP
  have e : h0 d z = KWTargetApproximation.U d (insertTime 0 z) - Real.log (z 2 * Pabs d (insertTime 0 z)) := rfl
  have eS : Real.sqrt (KWHEntAtoms340.pR d z ^ 2 + KWHEntAtoms340.pI d z ^ 2) = Pabs d (insertTime 0 z) := rfl
  have eH : KWHEntAtoms340.hU d z = Real.exp (-(KWTargetApproximation.U d (insertTime 0 z))) := rfl
  rw [e, eS, eH, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hpos]
  ring

/-- Row: the Higgs `dU/dy` clause from `∇₂ h0 = ∇₂ U - 1/y - ∇₂ log|P|`. -/
theorem higgs_dy_row (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD ε : ℝ) (hreg : Reg081 d D dD)
    (h18 : H081 d D dD ε) (z : SpatialPoint) (hz : z ∈ KWEnergyStepC3S11Lean245.strip D dD) :
    |KWHEntAtoms340.gU d z 2 - 1 / z 2 - lP d z 2| ≤ ε / z 2 := by
  obtain ⟨hP, hj⟩ := hreg z hz
  obtain ⟨hU, hr, hi⟩ := hj 2
  have hg := gH0_eq d z 2 (strip_y hz) hP hU hr hi
  have hs : (Pi.single (Fin.succ (2 : Fin 3)) (1 : ℝ) : Fin 4 → ℝ) 3 = 1 := by
    rw [show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl]; exact Pi.single_eq_same _ _
  rw [hs] at hg
  rw [← hg]
  exact atom_scale _ _ _ _ (strip_y hz) (h18 z hz 2)

/-- Row: the horizontal connection clause from `∇ᵢ h0 = ∇ᵢ U - ∇ᵢ log|P|` (`i = 0, 1`). -/
theorem conn_row (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD ε : ℝ) (hreg : Reg081 d D dD)
    (h18 : H081 d D dD ε) (z : SpatialPoint) (hz : z ∈ KWEnergyStepC3S11Lean245.strip D dD) (i : Fin 3)
    (hi3 : i.succ ≠ 3) :
    |KWHEntAtoms340C.gUC d z i - lP d z i| ≤ ε / z 2 := by
  obtain ⟨hP, hj⟩ := hreg z hz
  obtain ⟨hU, hr, hi⟩ := hj i
  have hg := gH0_eq d z i (strip_y hz) hP hU hr hi
  have hs : (Pi.single i.succ (1 : ℝ) : Fin 4 → ℝ) 3 = 0 := by
    rw [Pi.single_apply, if_neg (Ne.symm hi3)]
  rw [hs, zero_div, sub_zero] at hg
  have e : KWHEntAtoms340C.gUC d z i = KWHEntAtoms340.gU d z i := rfl
  rw [e, ← hg]
  exact atom_scale _ _ _ _ (strip_y hz) (h18 z hz i)

/-- **HiggsAtoms discharged** with the concrete `h0 := U - log (y|P|)` and `lP := ∇ log|P|`. -/
theorem higgsAtoms_of_081 (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ) (θ : SpatialPoint → ℝ)
    (ε G : ℝ) (hreg : Reg081 d D dD) (h18 : H081 d D dD ε) (hG : GradBound d D dD G)
    (hθ : ThetaBranch d D dD θ) :
    KWHEntAtoms340.HiggsAtoms d D dD θ (h0 d) (lP d) ε G := by
  intro z hz
  obtain ⟨hc, hs⟩ := hθ z hz
  refine ⟨hc, hs, higgs_exp_row d z (strip_y hz) (hreg z hz).1, ?_, higgs_dy_row d D dD ε hreg h18 z hz,
    hG z hz 2⟩
  have h1 := h18 z hz 0
  have h2 : 0 ≤ z 2 * |gH0 d z 0| := mul_nonneg (strip_y hz).le (abs_nonneg _)
  linarith

/-- **ConnAtoms discharged** with `lP := ∇ log|P|`. -/
theorem connAtoms_of_081 (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (g : SpatialPoint → Fin 4 → ℝ) (ε G L : ℝ) (hreg : Reg081 d D dD) (h18 : H081 d D dD ε)
    (hG : GradBound d D dD G) (hgL : GBound D dD g L) :
    KWHEntAtoms340C.ConnAtoms d D dD g (lP d) ε G L := by
  intro z hz
  exact ⟨conn_row d D dD ε hreg h18 z hz 0 (by decide), conn_row d D dD ε hreg h18 z hz 1 (by decide),
    hG z hz, hgL z hz⟩

/-- **Consumer row**: `MultBound` of `Mθ` from 081 (18) (Lean form) via `KWReview340R.multBound_of_atoms_335`,
`κ = 2ε + (G + L) dD` (constant `24 κ`). -/
theorem multBound_of_081 (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ) (θ : SpatialPoint → ℝ)
    (g : SpatialPoint → Fin 4 → ℝ) (ε G L : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hG0 : 0 ≤ G) (hL0 : 0 ≤ L)
    (hreg : Reg081 d D dD) (h18 : H081 d D dD ε) (hG : GradBound d D dD G) (hθ : ThetaBranch d D dD θ)
    (hgL : GBound D dD g L) :
    KWEnergyStepC3WDNorm265.MultBound D dD (24 * (2 * ε + (G + L) * dD)) (KWMTheta307.Mth d θ g) :=
  KWReview340R.multBound_of_atoms_335 d D dD θ g (h0 d) (lP d) ε G L hε0 hε1 hG0 hL0
    (connAtoms_of_081 d D dD g ε G L hreg h18 hG hgL) (higgsAtoms_of_081 d D dD θ ε G hreg h18 hG hθ)

end KWHEntAtoms348
