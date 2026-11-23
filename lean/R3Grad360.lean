import Review357R

/-!
# Job 360: R3 `GradBound` from a root margin (`|∂ log|P|| ≤ |P'|/|P| ≤ 2/m`), and the export with R3 discharged

`P = (ζ - a)(ζ + a)` (`KWTargetApproximation.roots d = [(a,0),(-a,0)]`), `P' = slope = (ζ + a) + (ζ - a)`.
Along a coordinate axis, `∂ log|P| = (Pr ∂Pr + Pi ∂Pi)/|P|^2` (pinned `hasCoordDeriv_polyRe/Im` jets), so
`|∂ log|P|| ≤ |P'|/|P|` by Cauchy-Schwarz, and `|P'|/|P| ≤ 1/|ζ-a| + 1/|ζ+a| ≤ 2/m` under the root margin `m`.
The `y` axis carries a zero jet (`|P|` is `y`-independent).
No `maxHeartbeats` option.
-/

set_option autoImplicit false

noncomputable section

namespace KWR3Grad360

open KWA3StaticSlices KWHEntAtoms348 KWH081L357

/-- Root margin: each point of `D` is at Euclidean distance `≥ m` from each root of `P`. -/
def RootMargin (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (m : ℝ) : Prop :=
  ∀ x ∈ D, ∀ c ∈ KWTargetApproximation.roots d, m ≤ ‖KWComplexRootPotential.factor c x.1 x.2‖

theorem polynomial_two (c1 c2 : ℝ × ℝ) (x w : ℝ) :
    KWComplexRootPotential.polynomial [c1, c2] x w =
      KWComplexRootPotential.factor c1 x w * KWComplexRootPotential.factor c2 x w := by
  simp [KWComplexRootPotential.polynomial]

theorem slope_two (c1 c2 : ℝ × ℝ) (x w : ℝ) :
    KWComplexRootPotential.slope [c1, c2] x w =
      KWComplexRootPotential.factor c2 x w + KWComplexRootPotential.factor c1 x w := by
  simp [KWComplexRootPotential.slope, KWComplexRootPotential.polynomial]

theorem pabs_eq_norm (d : KWTargetApproximation.Data) (q : KWStaticKWDerivatives.Point) :
    Pabs d q = ‖KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) (q 1) (q 2)‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  rfl

/-- The `Pr` jet along axis `a`. -/
noncomputable def vR (d : KWTargetApproximation.Data) (p : KWStaticKWDerivatives.Point) (a : Fin 4) : ℝ :=
  ![0, (KWComplexRootPotential.slope (KWTargetApproximation.roots d) (p 1) (p 2)).re,
    -(KWComplexRootPotential.slope (KWTargetApproximation.roots d) (p 1) (p 2)).im, 0] a

/-- The `Pi` jet along axis `a`. -/
noncomputable def vI (d : KWTargetApproximation.Data) (p : KWStaticKWDerivatives.Point) (a : Fin 4) : ℝ :=
  ![0, (KWComplexRootPotential.slope (KWTargetApproximation.roots d) (p 1) (p 2)).im,
    (KWComplexRootPotential.slope (KWTargetApproximation.roots d) (p 1) (p 2)).re, 0] a

/-- Axis derivative of `log |P|` at `P ≠ 0`. -/
theorem hasDerivAt_logP (d : KWTargetApproximation.Data) (p : KWStaticKWDerivatives.Point) (a : Fin 4)
    (hP : 0 < Pabs d p) :
    HasDerivAt (KWStaticKWDerivatives.slice (logP d) p a)
      ((KWTargetApproximation.Pr d p * vR d p a + KWTargetApproximation.Pi d p * vI d p a) / Pabs d p ^ 2)
      (p a) := by
  have hup : Function.update p a (p a) = p := Function.update_eq_self a p
  have hr : HasDerivAt (KWStaticKWDerivatives.slice (KWTargetApproximation.Pr d) p a) (vR d p a) (p a) :=
    KWScalarCoordinateBridge.hasCoordDeriv_polyRe (KWTargetApproximation.roots d) p a
  have hi : HasDerivAt (KWStaticKWDerivatives.slice (KWTargetApproximation.Pi d) p a) (vI d p a) (p a) :=
    KWScalarCoordinateBridge.hasCoordDeriv_polyIm (KWTargetApproximation.roots d) p a
  have hsq : 0 < KWTargetApproximation.Pr d p ^ 2 + KWTargetApproximation.Pi d p ^ 2 := Real.sqrt_pos.1 hP
  have hS := (hr.pow 2).add (hi.pow 2)
  have hne : KWStaticKWDerivatives.slice (KWTargetApproximation.Pr d) p a (p a) ^ 2
      + KWStaticKWDerivatives.slice (KWTargetApproximation.Pi d) p a (p a) ^ 2 ≠ 0 := by
    simp only [KWStaticKWDerivatives.slice, hup]; exact hsq.ne'
  have hQ := hS.sqrt hne
  have hne2 : Real.sqrt (KWStaticKWDerivatives.slice (KWTargetApproximation.Pr d) p a (p a) ^ 2
      + KWStaticKWDerivatives.slice (KWTargetApproximation.Pi d) p a (p a) ^ 2) ≠ 0 := by
    simp only [KWStaticKWDerivatives.slice, hup]; exact hP.ne'
  have hL := hQ.log hne2
  have e : Pabs d p = Real.sqrt (KWTargetApproximation.Pr d p ^ 2 + KWTargetApproximation.Pi d p ^ 2) := rfl
  convert hL using 1
  simp only [KWStaticKWDerivatives.slice, hup]
  rw [e, Real.sq_sqrt hsq.le]
  have hs0 : Real.sqrt (KWTargetApproximation.Pr d p ^ 2 + KWTargetApproximation.Pi d p ^ 2) ≠ 0 := hP.ne'
  field_simp
  have hss := Real.mul_self_sqrt hsq.le
  linear_combination (2 * (KWTargetApproximation.Pr d p * vR d p a + KWTargetApproximation.Pi d p * vI d p a)) * hss

/-- The axis jets are bounded by `|P'|`. -/
theorem jet_le (d : KWTargetApproximation.Data) (p : KWStaticKWDerivatives.Point) (a : Fin 4) :
    vR d p a ^ 2 + vI d p a ^ 2 ≤
      ‖KWComplexRootPotential.slope (KWTargetApproximation.roots d) (p 1) (p 2)‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  fin_cases a <;> simp [vR, vI] <;> nlinarith [mul_self_nonneg (KWComplexRootPotential.slope
    (KWTargetApproximation.roots d) (p 1) (p 2)).re, mul_self_nonneg (KWComplexRootPotential.slope
    (KWTargetApproximation.roots d) (p 1) (p 2)).im]

/-- **`|∂ log|P|| ≤ |P'|/|P|`** along every coordinate axis, at `P ≠ 0`. -/
theorem abs_coordDeriv_logP_le (d : KWTargetApproximation.Data) (p : KWStaticKWDerivatives.Point) (a : Fin 4)
    (hP : 0 < Pabs d p) :
    |KWStaticKWDerivatives.coordDeriv (logP d) p a| ≤
      ‖KWComplexRootPotential.slope (KWTargetApproximation.roots d) (p 1) (p 2)‖ / Pabs d p := by
  have hd : KWStaticKWDerivatives.coordDeriv (logP d) p a =
      (KWTargetApproximation.Pr d p * vR d p a + KWTargetApproximation.Pi d p * vI d p a) / Pabs d p ^ 2 :=
    (hasDerivAt_logP d p a hP).deriv
  have hsq : Pabs d p ^ 2 = KWTargetApproximation.Pr d p ^ 2 + KWTargetApproximation.Pi d p ^ 2 :=
    Real.sq_sqrt (by positivity)
  set s := ‖KWComplexRootPotential.slope (KWTargetApproximation.roots d) (p 1) (p 2)‖
  have hj := jet_le d p a
  have hnum : |KWTargetApproximation.Pr d p * vR d p a + KWTargetApproximation.Pi d p * vI d p a| ≤
      s * Pabs d p := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) hP.le)
    rw [mul_pow, hsq]
    nlinarith [sq_nonneg (KWTargetApproximation.Pr d p * vI d p a - KWTargetApproximation.Pi d p * vR d p a),
      sq_nonneg (KWTargetApproximation.Pr d p), sq_nonneg (KWTargetApproximation.Pi d p)]
  rw [hd, abs_div, abs_of_pos (pow_pos hP 2), div_le_div_iff₀ (pow_pos hP 2) hP]
  nlinarith [hnum, hP]

/-- `y`-independence: the `y`-component of `∇ log|P|` vanishes. -/
theorem lP_y_eq_zero (d : KWTargetApproximation.Data) (z : SpatialPoint) (hP : 0 < Pabs d (insertTime 0 z)) :
    lP d z 2 = 0 := by
  have h := (hasDerivAt_logP d (insertTime 0 z) (Fin.succ 2) hP).deriv
  have e : lP d z 2 = deriv (KWStaticKWDerivatives.slice (logP d) (insertTime 0 z) (Fin.succ 2))
      (insertTime 0 z (Fin.succ 2)) := rfl
  rw [e, h]
  simp [vR, vI]

/-- `|P'|/|P| ≤ 2/m` under the root margin (`P' = (ζ+a) + (ζ-a)`, `P = (ζ-a)(ζ+a)`). -/
theorem slope_div_le (d : KWTargetApproximation.Data) (x w m : ℝ) (hm : 0 < m)
    (h1 : m ≤ ‖KWComplexRootPotential.factor (d.a, 0) x w‖)
    (h2 : m ≤ ‖KWComplexRootPotential.factor (-d.a, 0) x w‖) :
    ‖KWComplexRootPotential.slope (KWTargetApproximation.roots d) x w‖ /
      ‖KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) x w‖ ≤ 2 / m := by
  have er : KWTargetApproximation.roots d = [(d.a, 0), (-d.a, 0)] := rfl
  rw [er, slope_two, polynomial_two, norm_mul]
  set u := ‖KWComplexRootPotential.factor (d.a, 0) x w‖
  set v := ‖KWComplexRootPotential.factor (-d.a, 0) x w‖
  have hu : 0 < u := lt_of_lt_of_le hm h1
  have hv : 0 < v := lt_of_lt_of_le hm h2
  have ht := norm_add_le (KWComplexRootPotential.factor (-d.a, 0) x w) (KWComplexRootPotential.factor (d.a, 0) x w)
  rw [div_le_div_iff₀ (mul_pos hu hv) hm]
  nlinarith [mul_le_mul_of_nonneg_left h1 hv.le, mul_le_mul_of_nonneg_left h2 hu.le]

theorem pabs_pos_of_margin (d : KWTargetApproximation.Data) (q : KWStaticKWDerivatives.Point) (m : ℝ)
    (hm : 0 < m) (h1 : m ≤ ‖KWComplexRootPotential.factor (d.a, 0) (q 1) (q 2)‖)
    (h2 : m ≤ ‖KWComplexRootPotential.factor (-d.a, 0) (q 1) (q 2)‖) : 0 < Pabs d q := by
  have er : KWTargetApproximation.roots d = [(d.a, 0), (-d.a, 0)] := rfl
  rw [pabs_eq_norm, er, polynomial_two, norm_mul]
  exact mul_pos (lt_of_lt_of_le hm h1) (lt_of_lt_of_le hm h2)

/-- **(a) R3 discharged**: `GradBound d D r (2/m)` from the root margin `m > 0` (no bound on `D` needed). -/
theorem gradBound_of_margin (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (r m : ℝ) (hm : 0 < m)
    (hD : RootMargin d D m) : GradBound d D r (2 / m) := by
  intro z hz j
  have h1 : m ≤ ‖KWComplexRootPotential.factor (d.a, 0) (z 0) (z 1)‖ :=
    hD _ hz.1 (d.a, 0) (by simp [KWTargetApproximation.roots])
  have h2 : m ≤ ‖KWComplexRootPotential.factor (-d.a, 0) (z 0) (z 1)‖ :=
    hD _ hz.1 (-d.a, 0) (by simp [KWTargetApproximation.roots])
  have hP : 0 < Pabs d (insertTime 0 z) := pabs_pos_of_margin d (insertTime 0 z) m hm h1 h2
  have e : lP d z j = KWStaticKWDerivatives.coordDeriv (logP d) (insertTime 0 z) j.succ := rfl
  rw [e]
  calc _ ≤ _ := abs_coordDeriv_logP_le d (insertTime 0 z) j.succ hP
    _ = _ := by rw [pabs_eq_norm]; rfl
    _ ≤ 2 / m := slope_div_le d (z 0) (z 1) m hm h1 h2

/-- A positive root margin gives `RootFree`. -/
theorem rootFree_of_margin (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (m : ℝ) (hm : 0 < m)
    (hD : RootMargin d D m) : RootFree d D := by
  intro x hx
  constructor
  · intro h
    have h1 := hD x hx (d.a, 0) (by simp [KWTargetApproximation.roots])
    rw [h] at h1
    simp [KWComplexRootPotential.factor] at h1
    linarith
  · intro h
    have h1 := hD x hx (-d.a, 0) (by simp [KWTargetApproximation.roots])
    rw [h] at h1
    simp [KWComplexRootPotential.factor] at h1
    linarith

/-- **(b)** `KWReview357R.multBound_of_intGrad_local` with R3 (`GradBound`) and `RootFree` discharged by the
root margin, `G := 2/m`. Left: strip-local differentiability, `EtaFinite`, `IntGrad081`, the `ε` binders,
`ThetaBranch`, `GBound`. -/
theorem multBound_of_intGrad_margin (d : KWTargetApproximation.Data) (D Dp : Set (ℝ × ℝ)) (r : ℝ)
    (θ : SpatialPoint → ℝ) (g : SpatialPoint → Fin 4 → ℝ) (C L m : ℝ) (hD : D ⊆ Dp) (hm : 0 < m)
    (hmar : RootMargin d D m)
    (hs : ∀ z ∈ strip D r, DifferentiableAt ℝ d.scalar (z 0, z 1, z 2)) (hfin : EtaFinite d Dp r)
    (hig : IntGrad081 d D Dp C r)
    (hε0 : 0 ≤ (1 + C) * eta d Dp (5 * r / 4)) (hε1 : (1 + C) * eta d Dp (5 * r / 4) ≤ 1)
    (hL0 : 0 ≤ L) (hθ : ThetaBranch d D r θ) (hgL : GBound D r g L) :
    KWEnergyStepC3WDNorm265.MultBound D r (24 * (2 * ((1 + C) * eta d Dp (5 * r / 4)) + (2 / m + L) * r))
      (KWMTheta307.Mth d θ g) :=
  KWReview357R.multBound_of_intGrad_local d D Dp r θ g C (2 / m) L hD (rootFree_of_margin d D m hm hmar) hs
    hfin hig hε0 hε1 (div_nonneg zero_le_two hm.le) hL0 (gradBound_of_margin d D r m hm hmar) hθ hgL

end KWR3Grad360
