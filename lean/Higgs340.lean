import MTheta307

/-!
# Job 340: the `HHiggs` atoms (322 R-b, Higgs family) from the staticSliceBackground closed forms

`HHiggs` is quoted verbatim from `HEnt322.lean:1048-1051` (322 is uncompiled, so it is restated here).
The 081 (18) content (`|h0| ≤ ε`, `y |∂ h0| ≤ ε`) and the expansion `h0 = U - log (y |P|)` enter only through
the named pointwise Prop `HiggsAtoms`. No `maxHeartbeats` option.
-/

set_option autoImplicit false

noncomputable section

namespace KWHEntAtoms340

open KWA3StaticSlices KWStaticKWAlgebra

/-- 322 `HHiggs` (verbatim, HEnt322.lean:1048-1051). -/
def HHiggs (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ) (θ : SpatialPoint → ℝ)
    (κ : ℝ) : Prop :=
  ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD, ∀ l k,
    |KWLeafO112.rotT (θ z) ((staticSliceBackground d).2 z l) k - KWLeafO112.frozenPhi z l k| ≤ κ / z 2

/-- Slice gradient of `U` (the connection/Higgs closed forms use `gradient U` at time zero). -/
def gU (d : KWTargetApproximation.Data) (z : SpatialPoint) (j : Fin 3) : ℝ :=
  KWStaticKWReconstruction.gradient (KWTargetApproximation.U d) j (insertTime 0 z)

def hU (d : KWTargetApproximation.Data) (z : SpatialPoint) : ℝ :=
  Real.exp (-(KWTargetApproximation.U d (insertTime 0 z)))

def pR (d : KWTargetApproximation.Data) (z : SpatialPoint) : ℝ := KWTargetApproximation.Pr d (insertTime 0 z)

def pI (d : KWTargetApproximation.Data) (z : SpatialPoint) : ℝ := KWTargetApproximation.Pi d (insertTime 0 z)

/-- Closed form of the connection slice: `staticA (∇U)`. -/
theorem conn_closed (d : KWTargetApproximation.Data) (z : SpatialPoint) :
    (staticSliceBackground d).1 z = staticA (gU d z) := rfl

/-- Closed form of the Higgs slice: `staticPhi (e^{-U}) Pr Pi (∇U)`. -/
theorem higgs_closed (d : KWTargetApproximation.Data) (z : SpatialPoint) :
    (staticSliceBackground d).2 z = staticPhi (hU d z) (pR d z) (pI d z) (gU d z) := rfl

/-- Named Higgs-side atoms on the strip (081 (18) plus the expansion `h0 = U - log (y|P|)`, `ℓ = ∇ log|P|`):
`θ` is a branch of `arg P`; `e^{-U}|P| y = e^{-h0}`; `|h0| ≤ ε`; `|∂_y U - 1/y - ℓ_y| ≤ ε/y`; `|ℓ_y| ≤ G`. -/
def HiggsAtoms (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ) (θ : SpatialPoint → ℝ)
    (h0 : SpatialPoint → ℝ) (lP : SpatialPoint → Fin 3 → ℝ) (ε G : ℝ) : Prop :=
  ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD,
    Real.cos (θ z) * Real.sqrt (pR d z ^ 2 + pI d z ^ 2) = pR d z ∧
    Real.sin (θ z) * Real.sqrt (pR d z ^ 2 + pI d z ^ 2) = pI d z ∧
    hU d z * Real.sqrt (pR d z ^ 2 + pI d z ^ 2) * z 2 = Real.exp (-h0 z) ∧
    |h0 z| ≤ ε ∧
    |gU d z 2 - 1 / z 2 - lP z 2| ≤ ε / z 2 ∧
    |lP z 2| ≤ G

theorem abs_le_div_of_mul (x κ y : ℝ) (hy : 0 < y) (h : |x * y| ≤ κ) : |x| ≤ κ / y := by
  rw [le_div_iff₀ hy]
  rwa [abs_mul, abs_of_pos hy] at h

theorem finish (x ε b y dD κ : ℝ) (hy : 0 < y) (hyd : y < dD) (hb : 0 ≤ b) (hκ : ε + b * dD ≤ κ)
    (hx : |x| ≤ ε / y + b) : |x| ≤ κ / y := by
  rw [le_div_iff₀ hy]
  have h1 : |x| * y ≤ (ε / y + b) * y := mul_le_mul_of_nonneg_right hx hy.le
  have h2 : (ε / y + b) * y = ε + b * y := by field_simp
  have h3 : b * y ≤ b * dD := mul_le_mul_of_nonneg_left hyd.le hb
  linarith

/-- The Higgs atom value `h |P| - 1/y = (e^{-h0} - 1)/y` is within `2ε/y` (the 286 (c) entry). -/
theorem higgs_diag (X h S y E ε κ : ℝ) (hy : 0 < y) (hXS : X = h * S) (hh : h * S * y = E)
    (h0 : ℝ) (hE0 : E = Real.exp (-h0))
    (h0e : |h0| ≤ ε) (hε : ε ≤ 1) (hκ : 2 * ε ≤ κ) : |X - 1 / y| ≤ κ / y := by
  apply abs_le_div_of_mul _ _ _ hy
  have hy1 : (1 / y) * y = 1 := by field_simp
  have e : (X - 1 / y) * y = Real.exp (-h0) - 1 := by
    rw [← hE0]; linear_combination y * hXS + hh - hy1
  rw [e]
  have hb := Real.abs_exp_sub_one_le (x := -h0) (by rw [abs_neg]; linarith)
  rw [abs_neg] at hb
  linarith

/-- **First test / HHiggs**: every Higgs entry on the strip, `κ = 2ε + (G + L)·dD`. -/
theorem hHiggs_of_atoms (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ) (θ : SpatialPoint → ℝ)
    (h0 : SpatialPoint → ℝ) (lP : SpatialPoint → Fin 3 → ℝ) (ε G L : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hG : 0 ≤ G) (hL : 0 ≤ L) (hA : HiggsAtoms d D dD θ h0 lP ε G) :
    HHiggs d D dD θ (2 * ε + (G + L) * dD) := by
  intro z hz l k
  obtain ⟨hc, hs, hh, h0e, hgy, hlP⟩ := hA z hz
  have hz' : (z 0, z 1) ∈ D ∧ 0 < z 2 ∧ z 2 < dD := hz
  have hy : 0 < z 2 := hz'.2.1
  have hyd : z 2 < dD := hz'.2.2
  have hdD : 0 < dD := lt_trans hy hyd
  have eκ : (G + L) * dD = G * dD + L * dD := by ring
  have hGd : 0 ≤ G * dD := mul_nonneg hG hdD.le
  have hLd : 0 ≤ L * dD := mul_nonneg hL hdD.le
  have hk : 0 ≤ (2 * ε + (G + L) * dD) / z 2 := div_nonneg (by linarith) hy.le
  have hpy := Real.cos_sq_add_sin_sq (θ z)
  set S := Real.sqrt (pR d z ^ 2 + pI d z ^ 2) with hS
  match l, k with
  | 0, 0 =>
    show |gU d z 2 - 1 / z 2| ≤ _
    obtain ⟨a1, a2⟩ := abs_le.mp hgy
    obtain ⟨b1, b2⟩ := abs_le.mp hlP
    exact finish _ ε G _ dD _ hy hyd hG (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
  | 0, 1 =>
    show |Real.cos (θ z) * 0 + Real.sin (θ z) * 0 - 0| ≤ _
    rw [show Real.cos (θ z) * 0 + Real.sin (θ z) * 0 - 0 = (0 : ℝ) by ring, abs_zero]; exact hk
  | 0, 2 =>
    show |-Real.sin (θ z) * 0 + Real.cos (θ z) * 0 - 0| ≤ _
    rw [show -Real.sin (θ z) * 0 + Real.cos (θ z) * 0 - 0 = (0 : ℝ) by ring, abs_zero]; exact hk
  | 1, 0 =>
    show |(0 : ℝ) - 0| ≤ _
    rw [sub_zero, abs_zero]; exact hk
  | 1, 1 =>
    show |Real.cos (θ z) * (hU d z * pR d z) + Real.sin (θ z) * (hU d z * pI d z) - 1 / z 2| ≤ _
    exact higgs_diag _ (hU d z) S (z 2) (Real.exp (-h0 z)) ε _ hy
      (by linear_combination (-(hU d z * Real.cos (θ z))) * hc + (-(hU d z * Real.sin (θ z))) * hs
            + (hU d z * S) * hpy)
      hh (h0 z) rfl h0e hε1 (by linarith)
  | 1, 2 =>
    show |-Real.sin (θ z) * (hU d z * pR d z) + Real.cos (θ z) * (hU d z * pI d z) - 0| ≤ _
    rw [show -Real.sin (θ z) * (hU d z * pR d z) + Real.cos (θ z) * (hU d z * pI d z) - 0 = (0 : ℝ) by
      linear_combination (hU d z * Real.sin (θ z)) * hc - (hU d z * Real.cos (θ z)) * hs, abs_zero]
    exact hk
  | 2, 0 =>
    show |(0 : ℝ) - 0| ≤ _
    rw [sub_zero, abs_zero]; exact hk
  | 2, 1 =>
    show |Real.cos (θ z) * (-hU d z * pI d z) + Real.sin (θ z) * (hU d z * pR d z) - 0| ≤ _
    rw [show Real.cos (θ z) * (-hU d z * pI d z) + Real.sin (θ z) * (hU d z * pR d z) - 0 = (0 : ℝ) by
      linear_combination (hU d z * Real.cos (θ z)) * hs - (hU d z * Real.sin (θ z)) * hc, abs_zero]
    exact hk
  | 2, 2 =>
    show |-Real.sin (θ z) * (-hU d z * pI d z) + Real.cos (θ z) * (hU d z * pR d z) - 1 / z 2| ≤ _
    exact higgs_diag _ (hU d z) S (z 2) (Real.exp (-h0 z)) ε _ hy
      (by linear_combination (-(hU d z * Real.cos (θ z))) * hc + (-(hU d z * Real.sin (θ z))) * hs
            + (hU d z * S) * hpy)
      hh (h0 z) rfl h0e hε1 (by linarith)
  | 3, 0 =>
    show |(0 : ℝ) - 0| ≤ _
    rw [sub_zero, abs_zero]; exact hk
  | 3, 1 =>
    show |Real.cos (θ z) * 0 + Real.sin (θ z) * 0 - 0| ≤ _
    rw [show Real.cos (θ z) * 0 + Real.sin (θ z) * 0 - 0 = (0 : ℝ) by ring, abs_zero]; exact hk
  | 3, 2 =>
    show |-Real.sin (θ z) * 0 + Real.cos (θ z) * 0 - 0| ≤ _
    rw [show -Real.sin (θ z) * 0 + Real.cos (θ z) * 0 - 0 = (0 : ℝ) by ring, abs_zero]; exact hk

end KWHEntAtoms340
