import Atoms348

/-!
# Job 357: `KWHEntAtoms348.H081` from the Lean form of 081 (18)

`η(r) := sup_{strip D⁺ r} |h0|` (081 (O), on the larger disk `D⁺`), and the Lean form of (18) on the strip
over `D`: `|h0| + y |∂ⱼ h0| ≤ (1 + C) η(5r/4)` (`Est18`). `Est18` *is* `H081` at `ε := (1+C) η(5r/4)`
(`h081_of_est18`, `Iff.rfl`). The size half of (18) (`|h0| ≤ η(5r/4)` on the strip over `D ⊆ D⁺`) is proved;
the gradient half (081 PROOF.md (b1)-(b4): 3-D interior gradient estimate) is the named Prop `IntGrad081`.
R2 (`Reg081`) is proved from root-freeness of `D` and differentiability of `d.scalar`.
No `maxHeartbeats` option.
-/

set_option autoImplicit false

noncomputable section

namespace KWH081L357

open KWA3StaticSlices KWHEntAtoms348

abbrev strip := KWEnergyStepC3S11Lean245.strip

/-- 081 (O): `η(r) := sup_{z ∈ strip D⁺ r} |h0 z|`. -/
def eta (d : KWTargetApproximation.Data) (Dp : Set (ℝ × ℝ)) (r : ℝ) : ℝ :=
  sSup ((fun z => |h0 d z|) '' strip Dp r)

/-- Lean form of 081 (18), componentwise gradient: `|h0| + y |∂ⱼ h0| ≤ (1 + C) η(5r/4)` on the strip over `D`. -/
def Est18 (d : KWTargetApproximation.Data) (D Dp : Set (ℝ × ℝ)) (C r : ℝ) : Prop :=
  ∀ z ∈ strip D r, ∀ j : Fin 3, |h0 d z| + z 2 * |gH0 d z j| ≤ (1 + C) * eta d Dp (5 * r / 4)

/-- The analytic residual (081 PROOF.md (b1)-(b4)): `y |∂ⱼ h0| ≤ C η(5r/4)` on the strip over `D`. -/
def IntGrad081 (d : KWTargetApproximation.Data) (D Dp : Set (ℝ × ℝ)) (C r : ℝ) : Prop :=
  ∀ z ∈ strip D r, ∀ j : Fin 3, z 2 * |gH0 d z j| ≤ C * eta d Dp (5 * r / 4)

/-- 081 (O) finiteness of `η(5r/4)` (the sup is over a bounded set). -/
def EtaFinite (d : KWTargetApproximation.Data) (Dp : Set (ℝ × ℝ)) (r : ℝ) : Prop :=
  BddAbove ((fun z => |h0 d z|) '' strip Dp (5 * r / 4))

/-- (18) is literally `H081` at `ε = (1 + C) η(5r/4)`. -/
theorem h081_iff_est18 (d : KWTargetApproximation.Data) (D Dp : Set (ℝ × ℝ)) (C r : ℝ) :
    H081 d D r ((1 + C) * eta d Dp (5 * r / 4)) ↔ Est18 d D Dp C r := Iff.rfl

theorem strip_mono {D Dp : Set (ℝ × ℝ)} {r : ℝ} (hD : D ⊆ Dp) {z : SpatialPoint}
    (hz : z ∈ strip D r) : z ∈ strip Dp (5 * r / 4) := by
  obtain ⟨h1, h2, h3⟩ := hz
  exact ⟨hD h1, h2, by linarith⟩

/-- Size half of (18): `|h0| ≤ η(5r/4)` on the strip over `D ⊆ D⁺`. -/
theorem size_le_eta (d : KWTargetApproximation.Data) (D Dp : Set (ℝ × ℝ)) (r : ℝ) (hD : D ⊆ Dp)
    (hfin : EtaFinite d Dp r) (z : SpatialPoint) (hz : z ∈ strip D r) :
    |h0 d z| ≤ eta d Dp (5 * r / 4) :=
  le_csSup hfin ⟨z, strip_mono hD hz, rfl⟩

/-- **(18) from its gradient half**: size half proved, gradient half `IntGrad081`. -/
theorem est18_of_intGrad (d : KWTargetApproximation.Data) (D Dp : Set (ℝ × ℝ)) (C r : ℝ) (hD : D ⊆ Dp)
    (hfin : EtaFinite d Dp r) (hg : IntGrad081 d D Dp C r) : Est18 d D Dp C r := by
  intro z hz j
  have h1 := size_le_eta d D Dp r hD hfin z hz
  have h2 := hg z hz j
  linarith

/-- **(a)** `H081` at `ε = (1 + C) η(5r/4)`. -/
theorem h081_of_intGrad (d : KWTargetApproximation.Data) (D Dp : Set (ℝ × ℝ)) (C r : ℝ) (hD : D ⊆ Dp)
    (hfin : EtaFinite d Dp r) (hg : IntGrad081 d D Dp C r) :
    H081 d D r ((1 + C) * eta d Dp (5 * r / 4)) :=
  est18_of_intGrad d D Dp C r hD hfin hg

/-! ## R2: `Reg081` from root-freeness and a differentiable scalar -/

/-- `D` avoids the roots `(±a, 0)` of `P`. -/
def RootFree (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ x ∈ D, x ≠ (d.a, 0) ∧ x ≠ (-d.a, 0)

theorem factor_ne (c : ℝ × ℝ) (x w : ℝ) (h : (x, w) ≠ c) : KWComplexRootPotential.factor c x w ≠ 0 := by
  intro h0
  have hr := congrArg Complex.re h0
  have hi := congrArg Complex.im h0
  simp [KWComplexRootPotential.factor] at hr hi
  exact h (Prod.ext (by linarith) (by linarith))

theorem poly_ne (d : KWTargetApproximation.Data) (x w : ℝ) (h1 : (x, w) ≠ (d.a, 0)) (h2 : (x, w) ≠ (-d.a, 0)) :
    KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) x w ≠ 0 := by
  have e : KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) x w =
      KWComplexRootPotential.factor (d.a, 0) x w * KWComplexRootPotential.factor (-d.a, 0) x w := by
    simp [KWComplexRootPotential.polynomial, KWTargetApproximation.roots]
  rw [e]
  exact mul_ne_zero (factor_ne _ _ _ h1) (factor_ne _ _ _ h2)

/-- `|P| > 0` wherever the complex polynomial is nonzero. -/
theorem pabs_pos_of_poly_ne (d : KWTargetApproximation.Data) (q : KWStaticKWDerivatives.Point)
    (h : KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) (q 1) (q 2) ≠ 0) :
    0 < Pabs d q := by
  have hn := Complex.normSq_pos.2 h
  rw [Complex.normSq_apply] at hn
  apply Real.sqrt_pos.2
  show 0 < (KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) (q 1) (q 2)).re ^ 2
    + (KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) (q 1) (q 2)).im ^ 2
  nlinarith

/-- R2 positivity: `|P| > 0` on the strip over a root-free `D`. -/
theorem pabs_pos_strip (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (r : ℝ) (hD : RootFree d D)
    (z : SpatialPoint) (hz : z ∈ strip D r) : 0 < Pabs d (insertTime 0 z) := by
  obtain ⟨h1, h2⟩ := hD _ hz.1
  exact pabs_pos_of_poly_ne d _ (poly_ne d (z 0) (z 1) h1 h2)

theorem slice_scalar_diff (d : KWTargetApproximation.Data) (hs : Differentiable ℝ d.scalar)
    (p : KWStaticKWDerivatives.Point) (a : Fin 4) :
    DifferentiableAt ℝ (KWStaticKWDerivatives.slice (KWTargetApproximation.U d) p a) (p a) := by
  have hu : DifferentiableAt ℝ (fun t => Function.update p a t) (p a) :=
    (hasDerivAt_update p a (p a)).differentiableAt
  have hc : ∀ i : Fin 4, DifferentiableAt ℝ (fun t => Function.update p a t i) (p a) :=
    fun i => differentiableAt_pi.1 hu i
  have hv : DifferentiableAt ℝ (fun t => (Function.update p a t 1, Function.update p a t 2,
      Function.update p a t 3)) (p a) := (hc 1).prodMk ((hc 2).prodMk (hc 3))
  exact (hs _).comp (p a) hv

/-- **R2 proved**: `Reg081` from root-freeness of `D` and differentiability of the scalar. -/
theorem reg081_of (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (r : ℝ) (hD : RootFree d D)
    (hs : Differentiable ℝ d.scalar) : Reg081 d D r := by
  intro z hz
  refine ⟨pabs_pos_strip d D r hD z hz, fun j => ⟨slice_scalar_diff d hs _ _, ?_, ?_⟩⟩
  · exact (KWScalarCoordinateBridge.hasCoordDeriv_polyRe (KWTargetApproximation.roots d) _ _).differentiableAt
  · exact (KWScalarCoordinateBridge.hasCoordDeriv_polyIm (KWTargetApproximation.roots d) _ _).differentiableAt

/-! ## (c) export at `H081` discharged -/

/-- **(c)** `MultBound (Mθ)` with `H081` and `Reg081` discharged; residual `IntGrad081`, `EtaFinite`,
the smallness `(1+C) η(5r/4) ≤ 1`, `GradBound` (R3), `ThetaBranch`, `GBound` (R4). -/
theorem multBound_of_intGrad (d : KWTargetApproximation.Data) (D Dp : Set (ℝ × ℝ)) (r : ℝ)
    (θ : SpatialPoint → ℝ) (g : SpatialPoint → Fin 4 → ℝ) (C G L : ℝ) (hD : D ⊆ Dp) (hroot : RootFree d D)
    (hs : Differentiable ℝ d.scalar) (hfin : EtaFinite d Dp r) (hig : IntGrad081 d D Dp C r)
    (hε0 : 0 ≤ (1 + C) * eta d Dp (5 * r / 4)) (hε1 : (1 + C) * eta d Dp (5 * r / 4) ≤ 1)
    (hG0 : 0 ≤ G) (hL0 : 0 ≤ L) (hG : GradBound d D r G) (hθ : ThetaBranch d D r θ) (hgL : GBound D r g L) :
    KWEnergyStepC3WDNorm265.MultBound D r (24 * (2 * ((1 + C) * eta d Dp (5 * r / 4)) + (G + L) * r))
      (KWMTheta307.Mth d θ g) :=
  multBound_of_081 d D r θ g _ G L hε0 hε1 hG0 hL0 (reg081_of d D r hroot hs)
    (h081_of_intGrad d D Dp C r hD hfin hig) hG hθ hgL

end KWH081L357
