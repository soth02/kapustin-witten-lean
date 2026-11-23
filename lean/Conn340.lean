import MTheta307

/-!
# Job 340: the `HConn` atoms (322 R-b, connection family) with the connection side expanded

`HConn` is quoted verbatim from `HEnt322.lean:1042-1046`. The connection slice is expanded to its closed form
`KWStaticKWReconstruction.connection U = reconstructedA (gradient U)`, i.e. `staticA (∇U) =
![0, ![∂₂U,0,0], ![-∂₁U,0,0], 0]` (`conn_closed_C`, by `rfl`). The 081 (18) content and the expansion
`∇U = ∇h0 + ∇log y + ∇log|P|` enter only through the named pointwise Prop `ConnAtoms`. No `maxHeartbeats`.
-/

set_option autoImplicit false

noncomputable section

namespace KWHEntAtoms340C

open KWA3StaticSlices KWStaticKWAlgebra

/-- 322 `HConn` (verbatim, HEnt322.lean:1042-1046). -/
def HConn (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ) (g : SpatialPoint → Fin 4 → ℝ)
    (κ : ℝ) : Prop :=
  ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD, ∀ l k,
    |(staticSliceBackground d).1 z l k + g z l * KWMTheta307.e0 k| ≤ κ / z 2

def gUC (d : KWTargetApproximation.Data) (z : SpatialPoint) (j : Fin 3) : ℝ :=
  KWStaticKWReconstruction.gradient (KWTargetApproximation.U d) j (insertTime 0 z)

/-- Connection closed form (expansion of `KWStaticKWReconstruction.connection U`). -/
theorem conn_closed_C (d : KWTargetApproximation.Data) (z : SpatialPoint) :
    (staticSliceBackground d).1 z = ![0, ![gUC d z 1, 0, 0], ![-gUC d z 0, 0, 0], 0] := rfl

/-- Named connection-side atoms on the strip (`ℓ = ∇ log|P|`, `g` the gradient slot, `L` its bound):
`|∂ᵢU - ℓᵢ| ≤ ε/y` for the two horizontal directions (081 (18): `y|∇h0| ≤ ε`, `∂ᵢ log y = 0`),
`|ℓⱼ| ≤ G`, `|g_l| ≤ L`. -/
def ConnAtoms (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ) (g : SpatialPoint → Fin 4 → ℝ)
    (lP : SpatialPoint → Fin 3 → ℝ) (ε G L : ℝ) : Prop :=
  ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD,
    |gUC d z 0 - lP z 0| ≤ ε / z 2 ∧ |gUC d z 1 - lP z 1| ≤ ε / z 2 ∧
    (∀ j, |lP z j| ≤ G) ∧ (∀ l, |g z l| ≤ L)

theorem finishC (x ε b y dD κ : ℝ) (hy : 0 < y) (hyd : y < dD) (hb : 0 ≤ b) (hκ : ε + b * dD ≤ κ)
    (hx : |x| ≤ ε / y + b) : |x| ≤ κ / y := by
  rw [le_div_iff₀ hy]
  have h1 : |x| * y ≤ (ε / y + b) * y := mul_le_mul_of_nonneg_right hx hy.le
  have h2 : (ε / y + b) * y = ε + b * y := by field_simp
  have h3 : b * y ≤ b * dD := mul_le_mul_of_nonneg_left hyd.le hb
  linarith

/-- **HConn** from the connection atoms, `κ = 2ε + (G + L)·dD`. -/
theorem hConn_of_atoms (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (g : SpatialPoint → Fin 4 → ℝ) (lP : SpatialPoint → Fin 3 → ℝ) (ε G L : ℝ) (hε0 : 0 ≤ ε)
    (hG : 0 ≤ G) (hL : 0 ≤ L) (hA : ConnAtoms d D dD g lP ε G L) :
    HConn d D dD g (2 * ε + (G + L) * dD) := by
  intro z hz l k
  obtain ⟨h0, h1, hlP, hg⟩ := hA z hz
  have hz' : (z 0, z 1) ∈ D ∧ 0 < z 2 ∧ z 2 < dD := hz
  have hy : 0 < z 2 := hz'.2.1
  have hyd : z 2 < dD := hz'.2.2
  have hdD : 0 < dD := lt_trans hy hyd
  have hGL : 0 ≤ G + L := add_nonneg hG hL
  have hGLd : 0 ≤ (G + L) * dD := mul_nonneg hGL hdD.le
  have hk : 0 ≤ (2 * ε + (G + L) * dD) / z 2 := div_nonneg (by linarith) hy.le
  have hκ : ε + (G + L) * dD ≤ 2 * ε + (G + L) * dD := by linarith
  have hey : 0 ≤ ε / z 2 := div_nonneg hε0 hy.le
  obtain ⟨p0, p1⟩ := abs_le.mp h0
  obtain ⟨q0, q1⟩ := abs_le.mp h1
  obtain ⟨l0a, l0b⟩ := abs_le.mp (hlP 0)
  obtain ⟨l1a, l1b⟩ := abs_le.mp (hlP 1)
  match l, k with
  | 0, 0 =>
    show |(0 : ℝ) + g z 0 * 1| ≤ _
    obtain ⟨g0, g1⟩ := abs_le.mp (hg 0)
    exact finishC _ ε (G + L) _ dD _ hy hyd hGL hκ (abs_le.mpr ⟨by linarith, by linarith⟩)
  | 0, 1 =>
    show |(0 : ℝ) + g z 0 * 0| ≤ _
    rw [show (0 : ℝ) + g z 0 * 0 = 0 by ring, abs_zero]; exact hk
  | 0, 2 =>
    show |(0 : ℝ) + g z 0 * 0| ≤ _
    rw [show (0 : ℝ) + g z 0 * 0 = 0 by ring, abs_zero]; exact hk
  | 1, 0 =>
    show |gUC d z 1 + g z 1 * 1| ≤ _
    obtain ⟨g0, g1⟩ := abs_le.mp (hg 1)
    exact finishC _ ε (G + L) _ dD _ hy hyd hGL hκ (abs_le.mpr ⟨by linarith, by linarith⟩)
  | 1, 1 =>
    show |(0 : ℝ) + g z 1 * 0| ≤ _
    rw [show (0 : ℝ) + g z 1 * 0 = 0 by ring, abs_zero]; exact hk
  | 1, 2 =>
    show |(0 : ℝ) + g z 1 * 0| ≤ _
    rw [show (0 : ℝ) + g z 1 * 0 = 0 by ring, abs_zero]; exact hk
  | 2, 0 =>
    show |-gUC d z 0 + g z 2 * 1| ≤ _
    obtain ⟨g0, g1⟩ := abs_le.mp (hg 2)
    exact finishC _ ε (G + L) _ dD _ hy hyd hGL hκ (abs_le.mpr ⟨by linarith, by linarith⟩)
  | 2, 1 =>
    show |(0 : ℝ) + g z 2 * 0| ≤ _
    rw [show (0 : ℝ) + g z 2 * 0 = 0 by ring, abs_zero]; exact hk
  | 2, 2 =>
    show |(0 : ℝ) + g z 2 * 0| ≤ _
    rw [show (0 : ℝ) + g z 2 * 0 = 0 by ring, abs_zero]; exact hk
  | 3, 0 =>
    show |(0 : ℝ) + g z 3 * 1| ≤ _
    obtain ⟨g0, g1⟩ := abs_le.mp (hg 3)
    exact finishC _ ε (G + L) _ dD _ hy hyd hGL hκ (abs_le.mpr ⟨by linarith, by linarith⟩)
  | 3, 1 =>
    show |(0 : ℝ) + g z 3 * 0| ≤ _
    rw [show (0 : ℝ) + g z 3 * 0 = 0 by ring, abs_zero]; exact hk
  | 3, 2 =>
    show |(0 : ℝ) + g z 3 * 0| ≤ _
    rw [show (0 : ℝ) + g z 3 * 0 = 0 by ring, abs_zero]; exact hk

end KWHEntAtoms340C
