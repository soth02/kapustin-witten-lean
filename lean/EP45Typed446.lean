import EP6Typed432

/-!
# EP45Typed446 (job energy-stepc3-ep45-typed-lean-446): the coordDeriv = deriv transfer and the differentiability gap

(b-cond) `gradient_eq_fderiv`: for a scalar differentiable at `p`, the typed `gradient` (a `coordDeriv`, i.e. a one-variable
`deriv` of a slice) equals the Frechet partial `fderiv f p (Pi.single j.succ 1)`.
(ii) GAP witness: `sK` is slice-regular (`KWCoordinateLaplacian.SliceRegular`, the regularity predicate of the pinned S1 layer)
at every point of the axis `x = w = 0`, yet `liftSpatial sK` is not differentiable at `bK = insertTime 0 (0,0,1)`, and there the
transfer fails (`gradient = 1`, Frechet partial `= 0`).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315.EP45Typed446

open KWA3StaticSlices KWEnergyStepC3H2Model315

/-- **(b-cond) transfer**: `gradient f j p = fderiv f p e_{j+1}` whenever `f` is differentiable at `p`. -/
theorem gradient_eq_fderiv (f : KWStaticKWDerivatives.Point → ℝ) (p : KWStaticKWDerivatives.Point) (j : Fin 3)
    (hf : DifferentiableAt ℝ f p) :
    KWStaticKWReconstruction.gradient f j p = fderiv ℝ f p (Pi.single j.succ 1) := by
  have hl : HasDerivAt (Function.update p j.succ) (Pi.single j.succ (1 : ℝ)) (p j.succ) :=
    hasDerivAt_update p j.succ (p j.succ)
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (p j.succ) hl (by simp)
  unfold KWStaticKWReconstruction.gradient KWStaticKWDerivatives.coordDeriv
  exact h.deriv

/-- Gap scalar: `sK (x, w, y) = x` on the plane `w = 0`, and `0` off it. -/
noncomputable def sK (q : KWCoordinateLaplacian.Point) : ℝ := if q.2.1 = 0 then q.1 else 0

/-- Its lift to the typed four-point. -/
noncomputable def fK : KWStaticKWDerivatives.Point → ℝ := KWScalarCoordinateBridge.liftSpatial sK

/-- Base point `p = insertTime 0 (0,0,1)` (`y = 1 > 0`, inside the E-P4t region `0 < z 2`). -/
noncomputable def bK : KWStaticKWDerivatives.Point := Pi.single 3 1

theorem fK_apply (p : KWStaticKWDerivatives.Point) : fK p = if p 2 = 0 then p 1 else 0 := rfl

theorem sK_sliceRegular (y : ℝ) : KWCoordinateLaplacian.SliceRegular sK (0, 0, y) := by
  have hx : KWCoordinateLaplacian.xSlice sK (0, 0, y) = fun t => t := by
    funext t; simp [KWCoordinateLaplacian.xSlice, sK]
  have hw : KWCoordinateLaplacian.wSlice sK (0, 0, y) = fun _ => 0 := by
    funext t; simp [KWCoordinateLaplacian.wSlice, sK]
  have hy : KWCoordinateLaplacian.ySlice sK (0, 0, y) = fun _ => 0 := by
    funext t; simp [KWCoordinateLaplacian.ySlice, sK]
  refine ⟨?_, ?_, ?_⟩
  · rw [hx]
    exact KWCoordinateLaplacian.sliceRegular1_of_jets _ (fun _ => 1) _ 0
      (Filter.Eventually.of_forall fun t => hasDerivAt_id t) (hasDerivAt_const _ _)
  · rw [hw]
    exact KWCoordinateLaplacian.sliceRegular1_of_jets _ (fun _ => 0) _ 0
      (Filter.Eventually.of_forall fun t => hasDerivAt_const t _) (hasDerivAt_const _ _)
  · rw [hy]
    exact KWCoordinateLaplacian.sliceRegular1_of_jets _ (fun _ => 0) _ 0
      (Filter.Eventually.of_forall fun t => hasDerivAt_const t _) (hasDerivAt_const _ _)

/-- Directional derivative along a line through `bK`, from Frechet differentiability. -/
theorem line_deriv (hd : DifferentiableAt ℝ fK bK) (e : KWStaticKWDerivatives.Point) :
    HasDerivAt (fun t : ℝ => fK (bK + t • e)) (fderiv ℝ fK bK e) 0 := by
  have hl : HasDerivAt (fun t : ℝ => bK + t • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add bK
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

theorem fK_line1 : (fun t : ℝ => fK (bK + t • (Pi.single 1 1 : KWStaticKWDerivatives.Point))) = fun t => t := by
  funext t; simp [fK_apply, bK, Pi.single_apply]

theorem fK_line2 : (fun t : ℝ => fK (bK + t • (Pi.single 2 1 : KWStaticKWDerivatives.Point))) = fun _ => 0 := by
  funext t; simp [fK_apply, bK, Pi.single_apply]

theorem fK_line12 : (fun t : ℝ => fK (bK + t • ((Pi.single 1 1 : KWStaticKWDerivatives.Point) + Pi.single 2 1))) = fun _ => 0 := by
  funext t; by_cases ht : t = 0 <;> simp [fK_apply, bK, Pi.single_apply, ht]

/-- **(ii) witness**: the slice-regular scalar `sK` has a non-differentiable lift at `bK`. -/
theorem fK_not_differentiableAt : ¬ DifferentiableAt ℝ fK bK := by
  intro hd
  have h1 := line_deriv hd (Pi.single 1 1 : KWStaticKWDerivatives.Point)
  have h2 := line_deriv hd (Pi.single 2 1 : KWStaticKWDerivatives.Point)
  have h12 := line_deriv hd ((Pi.single 1 1 : KWStaticKWDerivatives.Point) + Pi.single 2 1)
  rw [fK_line1] at h1
  rw [fK_line2] at h2
  rw [fK_line12] at h12
  have e1 : fderiv ℝ fK bK (Pi.single 1 1 : KWStaticKWDerivatives.Point) = 1 := h1.unique (hasDerivAt_id 0)
  have e2 : fderiv ℝ fK bK (Pi.single 2 1 : KWStaticKWDerivatives.Point) = 0 := h2.unique (hasDerivAt_const _ _)
  have e12 : fderiv ℝ fK bK ((Pi.single 1 1 : KWStaticKWDerivatives.Point) + Pi.single 2 1) = 0 := h12.unique (hasDerivAt_const _ _)
  rw [map_add, e1, e2] at e12
  norm_num at e12

/-- The typed gradient of `fK` at `bK` in the `x` direction is `1`. -/
theorem gradient_fK : KWStaticKWReconstruction.gradient fK 0 bK = 1 := by
  unfold KWStaticKWReconstruction.gradient KWStaticKWDerivatives.coordDeriv
  have : KWStaticKWDerivatives.slice fK bK (0 : Fin 3).succ = fun t => t := by
    funext t
    simp [KWStaticKWDerivatives.slice, fK_apply, bK, Function.update, Pi.single_apply]
  rw [this]
  exact deriv_id _

/-- **(C1)** the transfer fails without differentiability: at `bK` the typed gradient is `1`, the Frechet partial is `0`. -/
theorem transfer_fails_fK :
    KWStaticKWReconstruction.gradient fK 0 bK ≠ fderiv ℝ fK bK (Pi.single (0 : Fin 3).succ 1) := by
  rw [gradient_fK, fderiv_zero_of_not_differentiableAt fK_not_differentiableAt]
  simp

/-! ## The named missing clause and the transfer-enabled E-P4t row -/

open KWEnergyStepC3H2Model315.EP6Typed432 in
/-- **Missing clause** (not a field of `ValidData`, not implied by `SliceRegular`): the lifted scalar is Frechet
differentiable at every point `insertTime 0 z` with `0 < z 2`. -/
noncomputable def ScalarDiff (d : KWTargetApproximation.Data) : Prop :=
  ∀ z : SpatialPoint, 0 < z 2 → DifferentiableAt ℝ (KWTargetApproximation.U d) (insertTime 0 z)

/-- Frechet gradient difference (084's `∇h`, the true partials). -/
noncomputable def dgF (d : KWTargetApproximation.Data) (z : SpatialPoint) (j : Fin 3) : ℝ :=
  fderiv ℝ (KWTargetApproximation.U d) (insertTime 0 z) (Pi.single j.succ 1) -
    fderiv ℝ U2 (insertTime 0 z) (Pi.single j.succ 1)

/-- `GF d z = |∇h|` with Frechet partials. -/
noncomputable def GF (d : KWTargetApproximation.Data) (z : SpatialPoint) : ℝ :=
  Real.sqrt (dgF d z 0 ^ 2 + dgF d z 1 ^ 2 + dgF d z 2 ^ 2)

/-- 084 E-P4 with the true gradient (the form the written 084 argument produces). -/
noncomputable def EP4F (d : KWTargetApproximation.Data) (A Rs : ℝ) : Prop :=
  ∀ z : SpatialPoint, 0 < z 2 → EP6Typed432.r1s A Rs ≤ KWEnergyStepC3S7Lean246.rad z →
    z 2 * GF d z ≤ 25 * A * Rs / KWEnergyStepC3S7Lean246.rad z + 18 * d.a ^ 2 / KWEnergyStepC3S7Lean246.rad z ^ 2

theorem insertTime_pos (z : SpatialPoint) (hz : 0 < z 2) : 0 < (insertTime 0 z : KWStaticKWDerivatives.Point) 3 := hz

/-- The transfer on the typed datum: `dg = dgF` wherever `ScalarDiff` holds (U2 side: `Bg2Meas399.U2_differentiableAt`). -/
theorem dg_eq_dgF (d : KWTargetApproximation.Data) (hD : ScalarDiff d) (z : SpatialPoint) (hz : 0 < z 2) (j : Fin 3) :
    EP6Typed432.dg d z j = dgF d z j := by
  unfold EP6Typed432.dg dgF
  rw [gradient_eq_fderiv _ _ _ (hD z hz),
    gradient_eq_fderiv _ _ _ (Bg2Meas399.U2_differentiableAt _ (insertTime_pos z hz))]

theorem G_eq_GF (d : KWTargetApproximation.Data) (hD : ScalarDiff d) (z : SpatialPoint) (hz : 0 < z 2) :
    EP6Typed432.G d z = GF d z := by
  unfold EP6Typed432.G GF
  simp only [dg_eq_dgF d hD z hz]

/-- **(b)+(c) for E-P4t, conditional on the missing clause**: `ScalarDiff d → EP4F d A Rs → EP4t d A Rs`. -/
theorem EP4t_of_EP4F (d : KWTargetApproximation.Data) (A Rs : ℝ) (hD : ScalarDiff d) (h : EP4F d A Rs) :
    EP6Typed432.EP4t d A Rs := by
  intro z hz hr
  rw [G_eq_GF d hD z hz]
  exact h z hz hr

/-- **(d) conditional export**: S8 with E-P4t replaced by `ScalarDiff ∧ EP4F`; `MW43`, `EP5t` and E-A1 (`hconst`) named. -/
theorem S8Concl_of_MW43_EP4F (d : KWTargetApproximation.Data) (R0 C2 A Rs : ℝ) (hMW : MW43 C2)
    (ha : 0 < d.a) (hA : 0 ≤ A) (hRs : 4 * d.a ≤ Rs) (hD : ScalarDiff d) (h4 : EP4F d A Rs)
    (h5 : EP6Typed432.EP5t d A Rs) (hR0 : EP6Typed432.r1s A Rs ≤ R0)
    (hconst : 4 * C2 * ((53 * A * Rs + 10 * d.a) / R0) ≤ 1) :
    KWEnergyStepC3S8Lean297.S8Concl d R0 (2 * C2) :=
  EP6Typed432.S8Concl_of_MW43_EP6Adm d R0 C2 A Rs hMW ⟨ha, hA, hRs, EP4t_of_EP4F d A Rs hD h4, h5⟩ hR0 hconst

/-! ## (ii) GAP on the typed datum -/

/-- `ValidData` places no condition on `scalar`: replacing it keeps `ValidData`. -/
theorem validData_scalar_free (d : KWTargetApproximation.Data) (s : KWCoordinateLaplacian.Point → ℝ)
    (h : KWTargetApproximation.ValidData d) : KWTargetApproximation.ValidData { d with scalar := s } := h

/-- Spatial point `z0 = (0,0,1)`. -/
noncomputable def z0 : SpatialPoint := Pi.single 2 1

theorem insertTime_z0 : (insertTime 0 z0 : KWStaticKWDerivatives.Point) = bK := by
  funext i
  fin_cases i <;> rfl

/-- **(ii) GAP row**: for every datum `d`, the datum `d` with scalar `sK` fails `ScalarDiff` (while `sK` is slice-regular on
the axis, `sK_sliceRegular`, and `ValidData` is preserved, `validData_scalar_free`). -/
theorem not_scalarDiff_sK (d : KWTargetApproximation.Data) : ¬ ScalarDiff { d with scalar := sK } := by
  intro hD
  have h := hD z0 (by simp [z0])
  rw [insertTime_z0] at h
  exact fK_not_differentiableAt h

end KWEnergyStepC3H2Model315.EP45Typed446
