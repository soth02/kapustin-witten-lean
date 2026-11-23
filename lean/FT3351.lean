import GInLap347

/-! Job kernel-root-hgrad-gin-r3-repair-lean-351, first test: FT3 (299 Step 2), the model equation
`lap u2pt q = -((q1^2 + q2^2)^2 * exp (-2 u2pt q))` on `0 < q 3`, conjunct 2 of `DELTA347`
(GInLap347.lean). Slice first derivatives of `log F`, then slice second derivatives. -/

set_option autoImplicit false

noncomputable section

namespace KWHGradGIn351
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRootL1eAdapter247
open KWRootL1fGap254 KWRootTailDecaySat266 KWRootTailDecayHGrad289 KWHGradGT313 KWHGradGIn337
open KWHGradGIn347

/-- The model argument `F = y (x^2 + w^2) + 4 y^3 / 3`, so `u2pt = log F`. -/
def F2 (r : Point) : ℝ := r 3 * (r 1 ^ 2 + r 2 ^ 2) + 4 * r 3 ^ 3 / 3

theorem F2_pos (r : Point) (hy : 0 < r 3) : 0 < F2 r := by unfold F2; positivity

theorem coordDeriv_of_hasDerivAt (f : Point → ℝ) (r : Point) (ax : Fin 4) (v : ℝ)
    (h : HasDerivAt (KWStaticKWDerivatives.slice f r ax) v (r ax)) :
    KWStaticKWDerivatives.coordDeriv f r ax = v := h.deriv

/-! First slice derivatives of `u2pt`. -/

theorem d1_x (r : Point) (hy : 0 < r 3) :
    KWStaticKWDerivatives.coordDeriv u2pt r 1 = 2 * r 1 * r 3 / F2 r := by
  apply coordDeriv_of_hasDerivAt
  have e : KWStaticKWDerivatives.slice u2pt r 1 =
      fun t => Real.log (r 3 * (t ^ 2 + r 2 ^ 2) + 4 * r 3 ^ 3 / 3) := by
    funext t; simp [KWStaticKWDerivatives.slice, u2pt_eq, Function.update_apply]
  rw [e]
  have hF := F2_pos r hy
  have h := ((((hasDerivAt_id (r 1)).pow 2).add_const (r 2 ^ 2)).const_mul (r 3)).add_const
    (4 * r 3 ^ 3 / 3) |>.log (by unfold F2 at hF; simpa using hF.ne')
  convert h using 1
  unfold F2; simp; ring

theorem d1_w (r : Point) (hy : 0 < r 3) :
    KWStaticKWDerivatives.coordDeriv u2pt r 2 = 2 * r 2 * r 3 / F2 r := by
  apply coordDeriv_of_hasDerivAt
  have e : KWStaticKWDerivatives.slice u2pt r 2 =
      fun t => Real.log (r 3 * (r 1 ^ 2 + t ^ 2) + 4 * r 3 ^ 3 / 3) := by
    funext t; simp [KWStaticKWDerivatives.slice, u2pt_eq, Function.update_apply]
  rw [e]
  have hF := F2_pos r hy
  have h := (((((hasDerivAt_id (r 2)).pow 2).const_add (r 1 ^ 2)).const_mul (r 3)).add_const
    (4 * r 3 ^ 3 / 3)) |>.log (by unfold F2 at hF; simpa using hF.ne')
  convert h using 1
  unfold F2; simp; ring

theorem d1_y (r : Point) (hy : 0 < r 3) :
    KWStaticKWDerivatives.coordDeriv u2pt r 3 = (r 1 ^ 2 + r 2 ^ 2 + 4 * r 3 ^ 2) / F2 r := by
  apply coordDeriv_of_hasDerivAt
  have e : KWStaticKWDerivatives.slice u2pt r 3 =
      fun t => Real.log (t * (r 1 ^ 2 + r 2 ^ 2) + 4 * t ^ 3 / 3) := by
    funext t; simp [KWStaticKWDerivatives.slice, u2pt_eq, Function.update_apply]
  rw [e]
  have hF := F2_pos r hy
  have h := ((((hasDerivAt_id (r 3)).mul_const (r 1 ^ 2 + r 2 ^ 2)).add
    ((((hasDerivAt_id (r 3)).pow 3).const_mul 4).div_const 3)).log
    (by unfold F2 at hF; simpa using hF.ne'))
  convert h using 1
  unfold F2; simp; ring

/-! Second slice derivatives. -/

theorem d2_x (q : Point) (hy : 0 < q 3) :
    KWStaticKWDerivatives.coordDeriv (fun r => KWStaticKWDerivatives.coordDeriv u2pt r 1) q 1 =
      (2 * q 3 * F2 q - (2 * q 1 * q 3) ^ 2) / F2 q ^ 2 := by
  apply coordDeriv_of_hasDerivAt
  have e : KWStaticKWDerivatives.slice (fun r => KWStaticKWDerivatives.coordDeriv u2pt r 1) q 1 =
      fun t => 2 * t * q 3 / (q 3 * (t ^ 2 + q 2 ^ 2) + 4 * q 3 ^ 3 / 3) := by
    funext t
    simp only [KWStaticKWDerivatives.slice]
    rw [d1_x _ (by simpa [Function.update_apply] using hy)]
    simp [F2, Function.update_apply]
  rw [e]
  have hF := F2_pos q hy
  have h := (((hasDerivAt_id (q 1)).const_mul 2).mul_const (q 3)).div
    ((((hasDerivAt_id (q 1)).pow 2).add_const (q 2 ^ 2)).const_mul (q 3) |>.add_const
      (4 * q 3 ^ 3 / 3)) (by unfold F2 at hF; simpa using hF.ne')
  convert h using 1
  unfold F2; simp; ring

theorem d2_w (q : Point) (hy : 0 < q 3) :
    KWStaticKWDerivatives.coordDeriv (fun r => KWStaticKWDerivatives.coordDeriv u2pt r 2) q 2 =
      (2 * q 3 * F2 q - (2 * q 2 * q 3) ^ 2) / F2 q ^ 2 := by
  apply coordDeriv_of_hasDerivAt
  have e : KWStaticKWDerivatives.slice (fun r => KWStaticKWDerivatives.coordDeriv u2pt r 2) q 2 =
      fun t => 2 * t * q 3 / (q 3 * (q 1 ^ 2 + t ^ 2) + 4 * q 3 ^ 3 / 3) := by
    funext t
    simp only [KWStaticKWDerivatives.slice]
    rw [d1_w _ (by simpa [Function.update_apply] using hy)]
    simp [F2, Function.update_apply]
  rw [e]
  have hF := F2_pos q hy
  have h := (((hasDerivAt_id (q 2)).const_mul 2).mul_const (q 3)).div
    (((((hasDerivAt_id (q 2)).pow 2).const_add (q 1 ^ 2)).const_mul (q 3)).add_const
      (4 * q 3 ^ 3 / 3)) (by unfold F2 at hF; simpa using hF.ne')
  convert h using 1
  unfold F2; simp; ring

theorem d2_y (q : Point) (hy : 0 < q 3) :
    KWStaticKWDerivatives.coordDeriv (fun r => KWStaticKWDerivatives.coordDeriv u2pt r 3) q 3 =
      (8 * q 3 * F2 q - (q 1 ^ 2 + q 2 ^ 2 + 4 * q 3 ^ 2) ^ 2) / F2 q ^ 2 := by
  apply coordDeriv_of_hasDerivAt
  have hF := F2_pos q hy
  have h := ((((hasDerivAt_id (q 3)).pow 2).const_mul 4).const_add (q 1 ^ 2 + q 2 ^ 2)).div
    (((hasDerivAt_id (q 3)).mul_const (q 1 ^ 2 + q 2 ^ 2)).add
      ((((hasDerivAt_id (q 3)).pow 3).const_mul 4).div_const 3))
    (by unfold F2 at hF; simpa using hF.ne')
  have ev : KWStaticKWDerivatives.slice (fun r => KWStaticKWDerivatives.coordDeriv u2pt r 3) q 3
      =ᶠ[nhds (q 3)] fun t => (q 1 ^ 2 + q 2 ^ 2 + 4 * id t ^ 2) /
        (id t * (q 1 ^ 2 + q 2 ^ 2) + 4 * id t ^ 3 / 3) := by
    filter_upwards [lt_mem_nhds hy] with t ht
    simp only [KWStaticKWDerivatives.slice]
    rw [d1_y _ (by simpa [Function.update_apply] using ht)]
    simp [F2, Function.update_apply]
  have h' := h.congr_of_eventuallyEq ev
  convert h' using 1
  unfold F2; simp; ring

/-- FT3 (299 Step 2): the model equation for `u2`, conjunct 2 of `DELTA347`. -/
theorem ft3 (q : Point) (hy : 0 < q 3) :
    lap u2pt q = -((q 1 ^ 2 + q 2 ^ 2) ^ 2 * Real.exp (-2 * u2pt q)) := by
  have hF := F2_pos q hy
  have he2 : Real.exp (-2 * u2pt q) = 1 / F2 q ^ 2 := by
    rw [u2pt_eq, show -2 * Real.log (q 3 * (q 1 ^ 2 + q 2 ^ 2) + 4 * q 3 ^ 3 / 3) =
      -(Real.log (q 3 * (q 1 ^ 2 + q 2 ^ 2) + 4 * q 3 ^ 3 / 3) +
        Real.log (q 3 * (q 1 ^ 2 + q 2 ^ 2) + 4 * q 3 ^ 3 / 3)) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log (by unfold F2 at hF; exact hF)]
    unfold F2; field_simp; ring
  rw [lap_eq_coord, d2_x q hy, d2_w q hy, d2_y q hy, he2]
  field_simp
  unfold F2
  ring

end KWHGradGIn351
