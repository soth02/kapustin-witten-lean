import KerRealSeamBTruncatedPrimitives1192
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# J10 seam (b) unit U1c (1195): the truncated-primitive height identities (rows 15/18 + interval FTC)

Port of accepted Written 1174 PROOF Prop 2 Step 2, identities (2.2). For a field `f` that is C^∞ on the open upper
half space `spatialH` and satisfies rows 15 and 18 (`Rows1518`) there, and heights `0 < ε ≤ y`,

* `∂_w R_ε + ∂_x I_ε = A(·, y) − A(·, ε)` with `A = co 2 0 f` (row 18: `A_y = Cc_x + D_w`),
* `∂_w I_ε − ∂_x R_ε = B(·, y) − B(·, ε)` with `B = co 2 1 f` (row 15: `B_y = Cc_w − D_x`),

where `R_ε = truncR f ε y`, `I_ε = truncI f ε y` (sector coefficients `D = co 2 3 f`, `Cc = co 2 2 f`).

Route.
* The accepted U1b theorem `seamB_truncatedPrimitives1192` writes each plane derivative of `truncR`/`truncI` as the
  interval integral of the project's coordinate derivative `spatialCoordDeriv` along that plane axis.
* `scdHeight_hasDerivAt1195`: at a point of differentiability of the slice integrand, the height coordinate derivative
  `spatialCoordDeriv u ![q 0, q 1, s] 2` is the derivative of `t ↦ u ![q 0, q 1, t]` at `s`.
* `scdPlanar_intervalIntegrable1195`, `scdHeight_intervalIntegrable1195`: every integrand is continuous on
  `[[ε, y]] ⊆ (0, ∞)` (continuity of the Fréchet derivative of the C^1 slice integrand), hence interval integrable.
* On `[[ε, y]]` the rows turn the integrand sums into the height derivatives; `intervalIntegral.integral_eq_sub_of_hasDerivAt`
  gives the height differences.

`dX`, `dW` and `Rows1518` restate verbatim the premise-free definitions of the 1183 contract (src :48-51, :66-70);
`truncR`, `truncI` are those of the accepted U1b module. This module does not import the 1183 contract.
-/

set_option autoImplicit false

namespace KerRealSeamBTruncatedFTC1195

open MeasureTheory Set
open KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KerRealSeamBTruncatedPrimitives1192

/-- `∂_x φ` on `ℝ² = Fin 2 → ℝ` (q = (x, w)) (verbatim 1183 contract `dX`). -/
noncomputable def dX (φ : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : ℝ := fderiv ℝ φ q (Pi.single 0 1)

/-- `∂_w φ` on `ℝ² = Fin 2 → ℝ` (verbatim 1183 contract `dW`). -/
noncomputable def dW (φ : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : ℝ := fderiv ℝ φ q (Pi.single 1 1)

/-- Rows 15 and 18 at `z` (verbatim 1183 contract `Rows1518`): `−B_y + Cc_w − D_x = 0` and `A_y − Cc_x − D_w = 0`. -/
def Rows1518 (f : Field) (z : SpatialPoint) : Prop :=
  (-spatialCoordDeriv (co 2 1 f) z 2 + spatialCoordDeriv (co 2 2 f) z 1 -
      spatialCoordDeriv (co 2 3 f) z 0 = 0) ∧
  (spatialCoordDeriv (co 2 0 f) z 2 - spatialCoordDeriv (co 2 2 f) z 0 -
      spatialCoordDeriv (co 2 3 f) z 1 = 0)

/-- `n + 1 ≤ ∞` in `WithTop ℕ∞` (local copy of the 3-line proof of the U1b helper, so that only accepted U1b
suppliers are cited). -/
theorem natAddOne_le_infty1195 (n : ℕ) : ((n : WithTop ℕ∞) + 1) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  have h : ((n : WithTop ℕ∞) + 1) = (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by norm_cast
  rw [h]
  exact WithTop.coe_le_coe.2 le_top

/-- The height segment `[[ε, y]]` lies in `(0, ∞)` when `0 < ε ≤ y`. -/
theorem uIcc_sub_Ioi1195 {ε y : ℝ} (hε : 0 < ε) (hεy : ε ≤ y) : uIcc ε y ⊆ Ioi (0 : ℝ) := by
  rw [uIcc_of_le hεy]
  exact fun s hs => lt_of_lt_of_le hε hs.1

/-- A C^1 slice integrand is differentiable at every point of `ℝ² × (0, ∞)`. -/
theorem sliceDiff1195 (u : SpatialPoint → ℝ) (hF : ContDiffOn ℝ 1 (sliceFun1192 u) (univ ×ˢ Ioi (0 : ℝ)))
    (q : Fin 2 → ℝ) {s : ℝ} (hs : s ∈ Ioi (0 : ℝ)) : DifferentiableAt ℝ (sliceFun1192 u) (q, s) := by
  have hS : IsOpen ((univ : Set (Fin 2 → ℝ)) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  exact (hF.differentiableOn le_rfl).differentiableAt (hS.mem_nhds ⟨mem_univ _, hs⟩)

/-- Along a vertical line, `s ↦ fderiv (slice integrand) (q, s) v` is continuous on `(0, ∞)`. -/
theorem fderivSlice_continuousOn1195 (u : SpatialPoint → ℝ)
    (hF : ContDiffOn ℝ 1 (sliceFun1192 u) (univ ×ˢ Ioi (0 : ℝ))) (q : Fin 2 → ℝ) (v : (Fin 2 → ℝ) × ℝ) :
    ContinuousOn (fun s => fderiv ℝ (sliceFun1192 u) (q, s) v) (Ioi (0 : ℝ)) := by
  have hS : IsOpen ((univ : Set (Fin 2 → ℝ)) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hc : ContinuousOn (fun x => fderiv ℝ (sliceFun1192 u) x) (univ ×ˢ Ioi (0 : ℝ)) :=
    hF.continuousOn_fderiv_of_isOpen hS le_rfl
  have hc2 : ContinuousOn (fun s : ℝ => fderiv ℝ (sliceFun1192 u) (q, s)) (Ioi (0 : ℝ)) :=
    hc.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
      (fun t ht => ⟨mem_univ _, ht⟩)
  exact hc2.clm_apply continuousOn_const

/-- The height coordinate derivative is the Fréchet derivative of the slice integrand in direction `(0, 1)`. -/
theorem scdHeight_eq1195 (u : SpatialPoint → ℝ) (q : Fin 2 → ℝ) (s : ℝ)
    (hd : DifferentiableAt ℝ (sliceFun1192 u) (q, s)) :
    spatialCoordDeriv u (![q 0, q 1, s] : SpatialPoint) 2 =
      fderiv ℝ (sliceFun1192 u) (q, s) ((0 : Fin 2 → ℝ), (1 : ℝ)) := by
  have hγ : HasDerivAt (fun t : ℝ => (q, t)) ((0 : Fin 2 → ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s q).prodMk (hasDerivAt_id s)
  have hg : HasDerivAt (fun t => u (![q 0, q 1, t] : SpatialPoint))
      (fderiv ℝ (sliceFun1192 u) (q, s) ((0 : Fin 2 → ℝ), (1 : ℝ))) s :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (q, t)) s hd.hasFDerivAt hγ
  have hfun : (fun t => u (Function.update (![q 0, q 1, s] : SpatialPoint) 2 t)) =
      (fun t => u (![q 0, q 1, t] : SpatialPoint)) := by
    funext t
    congr 1
    funext i
    fin_cases i <;> rfl
  have hpt : (![q 0, q 1, s] : SpatialPoint) 2 = s := rfl
  show deriv (fun t => u (Function.update (![q 0, q 1, s] : SpatialPoint) 2 t))
      ((![q 0, q 1, s] : SpatialPoint) 2) = _
  rw [hpt, hfun]
  exact hg.deriv

/-- The height coordinate derivative is the derivative of the height slice `t ↦ u ![q 0, q 1, t]`. -/
theorem scdHeight_hasDerivAt1195 (u : SpatialPoint → ℝ) (q : Fin 2 → ℝ) (s : ℝ)
    (hd : DifferentiableAt ℝ (sliceFun1192 u) (q, s)) :
    HasDerivAt (fun t => u (![q 0, q 1, t] : SpatialPoint))
      (spatialCoordDeriv u (![q 0, q 1, s] : SpatialPoint) 2) s := by
  have hγ : HasDerivAt (fun t : ℝ => (q, t)) ((0 : Fin 2 → ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s q).prodMk (hasDerivAt_id s)
  rw [scdHeight_eq1195 u q s hd]
  exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (q, t)) s hd.hasFDerivAt hγ

/-- The plane coordinate derivatives are interval integrable on `[[ε, y]]`, `0 < ε ≤ y`. -/
theorem scdPlanar_intervalIntegrable1195 (u : SpatialPoint → ℝ)
    (hF : ContDiffOn ℝ 1 (sliceFun1192 u) (univ ×ˢ Ioi (0 : ℝ))) (q : Fin 2 → ℝ) (j : Fin 2)
    {ε y : ℝ} (hε : 0 < ε) (hεy : ε ≤ y) :
    IntervalIntegrable (fun s => spatialCoordDeriv u (![q 0, q 1, s] : SpatialPoint) (Fin.castSucc j))
      volume ε y := by
  have hab := uIcc_sub_Ioi1195 hε hεy
  refine ContinuousOn.intervalIntegrable ?_
  refine ((fderivSlice_continuousOn1195 u hF q ((Pi.single j 1 : Fin 2 → ℝ), (0 : ℝ))).mono hab).congr ?_
  intro s hs
  show spatialCoordDeriv u (![q 0, q 1, s] : SpatialPoint) (Fin.castSucc j) =
    fderiv ℝ (sliceFun1192 u) (q, s) ((Pi.single j 1 : Fin 2 → ℝ), (0 : ℝ))
  rw [scd_eq_partial1192 u q s j (sliceDiff1195 u hF q (hab hs))]
  rfl

/-- The height coordinate derivative is interval integrable on `[[ε, y]]`, `0 < ε ≤ y`. -/
theorem scdHeight_intervalIntegrable1195 (u : SpatialPoint → ℝ)
    (hF : ContDiffOn ℝ 1 (sliceFun1192 u) (univ ×ˢ Ioi (0 : ℝ))) (q : Fin 2 → ℝ)
    {ε y : ℝ} (hε : 0 < ε) (hεy : ε ≤ y) :
    IntervalIntegrable (fun s => spatialCoordDeriv u (![q 0, q 1, s] : SpatialPoint) 2) volume ε y := by
  have hab := uIcc_sub_Ioi1195 hε hεy
  refine ContinuousOn.intervalIntegrable ?_
  refine ((fderivSlice_continuousOn1195 u hF q ((0 : Fin 2 → ℝ), (1 : ℝ))).mono hab).congr ?_
  intro s hs
  show spatialCoordDeriv u (![q 0, q 1, s] : SpatialPoint) 2 =
    fderiv ℝ (sliceFun1192 u) (q, s) ((0 : Fin 2 → ℝ), (1 : ℝ))
  exact scdHeight_eq1195 u q s (sliceDiff1195 u hF q (hab hs))

/-- Interval FTC along the vertical segment: `∫_ε^y ∂_y u(q, s) ds = u(q, y) − u(q, ε)`. -/
theorem scdHeight_integral1195 (u : SpatialPoint → ℝ)
    (hF : ContDiffOn ℝ 1 (sliceFun1192 u) (univ ×ˢ Ioi (0 : ℝ))) (q : Fin 2 → ℝ)
    {ε y : ℝ} (hε : 0 < ε) (hεy : ε ≤ y) :
    ∫ s in ε..y, spatialCoordDeriv u (![q 0, q 1, s] : SpatialPoint) 2 =
      u (![q 0, q 1, y] : SpatialPoint) - u (![q 0, q 1, ε] : SpatialPoint) := by
  have hab := uIcc_sub_Ioi1195 hε hεy
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => u (![q 0, q 1, t] : SpatialPoint))
    (fun s hs => scdHeight_hasDerivAt1195 u q s (sliceDiff1195 u hF q (hab hs)))
    (scdHeight_intervalIntegrable1195 u hF q hε hεy)

/-- U1c (1195): the truncated-primitive height identities (1183 contract `U1c_stmt`; 1174 PROOF (2.2)). -/
theorem seamB_truncatedFTC1195 :
    ∀ f : Field, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH → (∀ z ∈ spatialH, Rows1518 f z) →
      ∀ ε y : ℝ, 0 < ε → ε ≤ y → ∀ q : Fin 2 → ℝ,
        dW (truncR f ε y) q + dX (truncI f ε y) q =
            co 2 0 f (![q 0, q 1, y] : SpatialPoint) - co 2 0 f (![q 0, q 1, ε] : SpatialPoint) ∧
        dW (truncI f ε y) q - dX (truncR f ε y) q =
            co 2 1 f (![q 0, q 1, y] : SpatialPoint) - co 2 1 f (![q 0, q 1, ε] : SpatialPoint) := by
  intro f hf hrows ε y hε hεy q
  have hab := uIcc_sub_Ioi1195 hε hεy
  have hF : ∀ k : ℕ, ContDiffOn ℝ 1 (sliceFun1192 (co 2 k f)) (univ ×ˢ Ioi (0 : ℝ)) := by
    intro k
    have h := (coSliceParam_contDiffOn1192 f hf k).of_le (natAddOne_le_infty1195 0)
    simpa using h
  obtain ⟨-, -, hU1b⟩ := seamB_truncatedPrimitives1192 f hf ε y hε hεy
  -- the four plane derivatives as interval integrals (accepted U1b)
  have hRw : dW (truncR f ε y) q =
      ∫ s in ε..y, spatialCoordDeriv (co 2 3 f) (![q 0, q 1, s] : SpatialPoint) 1 := (hU1b q 1).1
  have hRx : dX (truncR f ε y) q =
      ∫ s in ε..y, spatialCoordDeriv (co 2 3 f) (![q 0, q 1, s] : SpatialPoint) 0 := (hU1b q 0).1
  have hIw : dW (truncI f ε y) q =
      ∫ s in ε..y, spatialCoordDeriv (co 2 2 f) (![q 0, q 1, s] : SpatialPoint) 1 := (hU1b q 1).2
  have hIx : dX (truncI f ε y) q =
      ∫ s in ε..y, spatialCoordDeriv (co 2 2 f) (![q 0, q 1, s] : SpatialPoint) 0 := (hU1b q 0).2
  -- integrability of the four plane integrands
  have i31 : IntervalIntegrable (fun s => spatialCoordDeriv (co 2 3 f) (![q 0, q 1, s] : SpatialPoint) 1)
      volume ε y := scdPlanar_intervalIntegrable1195 (co 2 3 f) (hF 3) q 1 hε hεy
  have i30 : IntervalIntegrable (fun s => spatialCoordDeriv (co 2 3 f) (![q 0, q 1, s] : SpatialPoint) 0)
      volume ε y := scdPlanar_intervalIntegrable1195 (co 2 3 f) (hF 3) q 0 hε hεy
  have i21 : IntervalIntegrable (fun s => spatialCoordDeriv (co 2 2 f) (![q 0, q 1, s] : SpatialPoint) 1)
      volume ε y := scdPlanar_intervalIntegrable1195 (co 2 2 f) (hF 2) q 1 hε hεy
  have i20 : IntervalIntegrable (fun s => spatialCoordDeriv (co 2 2 f) (![q 0, q 1, s] : SpatialPoint) 0)
      volume ε y := scdPlanar_intervalIntegrable1195 (co 2 2 f) (hF 2) q 0 hε hεy
  -- the rows on the vertical segment
  have hz : ∀ s ∈ uIcc ε y, (![q 0, q 1, s] : SpatialPoint) ∈ spatialH := by
    intro s hs
    show (0 : ℝ) < (![q 0, q 1, s] : SpatialPoint) 2
    exact hab hs
  -- row 18: D_w + Cc_x = A_y
  have hsum18 : ∫ s in ε..y, (spatialCoordDeriv (co 2 3 f) (![q 0, q 1, s] : SpatialPoint) 1 +
        spatialCoordDeriv (co 2 2 f) (![q 0, q 1, s] : SpatialPoint) 0) =
      ∫ s in ε..y, spatialCoordDeriv (co 2 0 f) (![q 0, q 1, s] : SpatialPoint) 2 := by
    refine intervalIntegral.integral_congr ?_
    intro s hs
    have h18 := (hrows _ (hz s hs)).2
    show spatialCoordDeriv (co 2 3 f) (![q 0, q 1, s] : SpatialPoint) 1 +
        spatialCoordDeriv (co 2 2 f) (![q 0, q 1, s] : SpatialPoint) 0 =
      spatialCoordDeriv (co 2 0 f) (![q 0, q 1, s] : SpatialPoint) 2
    linarith
  -- row 15: Cc_w − D_x = B_y
  have hsum15 : ∫ s in ε..y, (spatialCoordDeriv (co 2 2 f) (![q 0, q 1, s] : SpatialPoint) 1 -
        spatialCoordDeriv (co 2 3 f) (![q 0, q 1, s] : SpatialPoint) 0) =
      ∫ s in ε..y, spatialCoordDeriv (co 2 1 f) (![q 0, q 1, s] : SpatialPoint) 2 := by
    refine intervalIntegral.integral_congr ?_
    intro s hs
    have h15 := (hrows _ (hz s hs)).1
    show spatialCoordDeriv (co 2 2 f) (![q 0, q 1, s] : SpatialPoint) 1 -
        spatialCoordDeriv (co 2 3 f) (![q 0, q 1, s] : SpatialPoint) 0 =
      spatialCoordDeriv (co 2 1 f) (![q 0, q 1, s] : SpatialPoint) 2
    linarith
  have hadd := intervalIntegral.integral_add i31 i20
  have hsub := intervalIntegral.integral_sub i21 i30
  have hA := scdHeight_integral1195 (co 2 0 f) (hF 0) q hε hεy
  have hB := scdHeight_integral1195 (co 2 1 f) (hF 1) q hε hεy
  refine ⟨?_, ?_⟩
  · rw [hRw, hIx, ← hadd, hsum18, hA]
  · rw [hIw, hRx, ← hsub, hsum15, hB]

end KerRealSeamBTruncatedFTC1195
