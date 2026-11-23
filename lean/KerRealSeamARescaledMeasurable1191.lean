import KerRealSectorTwoSeamAdapter1183

/-!
# J10 seam (a) unit SA6 (1191): a.e.-strong measurability of the rescaled sector-2 potential

`seamA_SA6_rescaledMeasurable1191` is, after definitional unfolding, the accepted contract unit
`KerRealSeamAPort1186.SA6_stmt` (contract src :131-134). This module does NOT import the 1186 contract.

Route (accepted Written 1172, contract SA6 guard; proof shape of the off-path 997, copied, not imported):
* `ScalarSmooth d` is `ContDiffOn ℝ ↑⊤ d.scalar {p | 0 < p.2.2}`; the slice scalar
  `z ↦ U d (insertTime 0 z)` is `d.scalar (z 0, z 1, z 2)` (`rfl`), so it is smooth on `spatialH`;
* the gradient entries are line derivatives of the slice scalar, hence continuous on the open `spatialH`;
* `Pr`, `Pi` are root polynomials in `z 0, z 1` (continuous everywhere);
* the 24 × 6 potential is continuous in its rows (finite-dimensional linear map), so `V2 d` is
  continuous on `spatialH`; the Whitney affine map sends the open unit ball into `spatialH`;
* `ContinuousOn.aestronglyMeasurable` on the open (hence measurable) unit ball.

Only Mathlib theorems and on-path definitions (`rfl` unfoldings) are used.
-/

set_option autoImplicit false
noncomputable section

namespace KerRealSeamARescaledMeasurable1191

open MeasureTheory Set
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation
open KerRealSectorTwoSeamAdapter1183

/-! ## Bridge identities (definitional) -/

/-- The slice scalar is the data scalar at the coordinate triple. -/
theorem sliceScalar_eq1191 (d : Data) (z : SpatialPoint) :
    U d (insertTime 0 z) = d.scalar (z 0, z 1, z 2) := rfl

/-- `Pr` on the slice is the real part of the root polynomial in `z 0, z 1`. -/
theorem slicePr_eq1191 (d : Data) (z : SpatialPoint) :
    Pr d (insertTime 0 z) = (KWComplexRootPotential.polynomial (roots d) (z 0) (z 1)).re := rfl

/-- `Pi` on the slice is the imaginary part of the root polynomial in `z 0, z 1`. -/
theorem slicePi_eq1191 (d : Data) (z : SpatialPoint) :
    Pi d (insertTime 0 z) = (KWComplexRootPotential.polynomial (roots d) (z 0) (z 1)).im := rfl

/-- The gradient entries on the slice are the spatial coordinate derivatives of the slice scalar. -/
theorem sliceGradient_eq1191 (d : Data) (z : SpatialPoint) (j : Fin 3) :
    KWStaticKWReconstruction.gradient (U d) j (insertTime 0 z) =
      spatialCoordDeriv (fun w : SpatialPoint => U d (insertTime 0 w)) z j := by
  simp only [KWStaticKWReconstruction.gradient, KWStaticKWDerivatives.coordDeriv,
    spatialCoordDeriv, insertTime, Fin.cons_succ]
  congr 1
  funext s
  simp only [KWStaticKWDerivatives.slice, ← Fin.cons_update]

/-! ## Topology of the domains -/

theorem isOpen_spatialH1191 : IsOpen spatialH :=
  isOpen_lt continuous_const (continuous_apply 2)

theorem isOpen_ball908_1191 (c : SpatialPoint) (R : ℝ) :
    IsOpen (KerRealLocalSystem974.ball908 c R) := by
  unfold KerRealLocalSystem974.ball908
  rw [Set.setOf_and]
  exact isOpen_const.inter (isOpen_lt (by fun_prop) continuous_const)

/-- The Whitney affine map sends the open unit ball into the open half space. -/
theorem whitney_mapsTo1191 (c : SpatialPoint) (hc : 0 < c 2) :
    MapsTo (fun q : KerRealE1SymbolBridge924.Z => c + (c 2 / 4) • q)
      (KerRealLocalSystem974.ball908 0 1) spatialH := by
  intro q hq
  obtain ⟨-, hq⟩ := hq
  simp only [Fin.sum_univ_three, Pi.zero_apply, sub_zero] at hq
  show 0 < (c + (c 2 / 4) • q) 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hq2 : -1 < q 2 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  nlinarith [mul_pos hc (show 0 < q 2 + 1 by linarith)]

/-! ## Continuity of the slice scalar, its gradient and the root polynomial -/

theorem sliceScalar_contDiffOn1191 (d : Data) (hs : KWMinimumTarget.ScalarData d) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : SpatialPoint => U d (insertTime 0 w)) spatialH := by
  have hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d.scalar KWMinimumTarget.scalarHalfSpace := hs.1
  have htr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : SpatialPoint => (w 0, w 1, w 2)) :=
    (contDiff_apply ℝ ℝ (0 : Fin 3)).prodMk
      ((contDiff_apply ℝ ℝ (1 : Fin 3)).prodMk (contDiff_apply ℝ ℝ (2 : Fin 3)))
  have hmaps : MapsTo (fun w : SpatialPoint => (w 0, w 1, w 2)) spatialH
      KWMinimumTarget.scalarHalfSpace := fun w hw => hw
  exact hsm.comp htr.contDiffOn hmaps

/-- Line derivative along a coordinate equals the Fréchet derivative on the coordinate vector. -/
theorem lineDeriv_eq_fderiv1191 (g : SpatialPoint → ℝ) (z : SpatialPoint) (j : Fin 3)
    (hg : DifferentiableAt ℝ g z) :
    spatialCoordDeriv g z j = fderiv ℝ g z (Pi.single j 1) := by
  have hf : HasFDerivAt g (fderiv ℝ g z) (Function.update z j (z j)) := by
    simpa only [Function.update_eq_self] using hg.hasFDerivAt
  have h := hf.comp_hasDerivAt (z j) (hasDerivAt_update z j (z j))
  exact h.deriv

theorem coordDeriv_continuousOn1191 {g : SpatialPoint → ℝ} {s : Set SpatialPoint} (hs : IsOpen s)
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g s) (j : Fin 3) :
    ContinuousOn (fun z => spatialCoordDeriv g z j) s := by
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hfd := hg.continuousOn_fderiv_of_isOpen hs h1
  have happ : ContinuousOn (fun z => fderiv ℝ g z (Pi.single j 1)) s :=
    hfd.clm_apply continuousOn_const
  refine happ.congr fun z hz => ?_
  exact lineDeriv_eq_fderiv1191 g z j
    ((hg.differentiableOn h1).differentiableAt (hs.mem_nhds hz))

theorem sliceGradient_continuousOn1191 (d : Data) (hs : KWMinimumTarget.ScalarData d) (j : Fin 3) :
    ContinuousOn (fun z : SpatialPoint => KWStaticKWReconstruction.gradient (U d) j (insertTime 0 z))
      spatialH := by
  have h := coordDeriv_continuousOn1191 isOpen_spatialH1191 (sliceScalar_contDiffOn1191 d hs) j
  exact h.congr fun z _ => sliceGradient_eq1191 d z j

theorem rootPolynomial_continuous1191 (d : Data) :
    Continuous fun z : SpatialPoint => KWComplexRootPotential.polynomial (roots d) (z 0) (z 1) := by
  simp only [KWComplexRootPotential.polynomial, KWComplexRootPotential.factor, roots,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  fun_prop

theorem slicePr_continuous1191 (d : Data) :
    Continuous fun z : SpatialPoint => Pr d (insertTime 0 z) :=
  Complex.continuous_re.comp (rootPolynomial_continuous1191 d)

theorem slicePi_continuous1191 (d : Data) :
    Continuous fun z : SpatialPoint => Pi d (insertTime 0 z) :=
  Complex.continuous_im.comp (rootPolynomial_continuous1191 d)

/-! ## Continuity of the potential rows, matrix and operator on `spatialH` -/

theorem rows_continuousOn1191 (d : Data) (hs : KWMinimumTarget.ScalarData d) :
    ContinuousOn (fun z => KerRealEvenSixNormalForm1177.potentialRows2 d z) spatialH := by
  have hU : ContinuousOn (fun z : SpatialPoint => U d (insertTime 0 z)) spatialH :=
    (sliceScalar_contDiffOn1191 d hs).continuousOn
  have hh : ContinuousOn (fun z : SpatialPoint => Real.exp (-U d (insertTime 0 z))) spatialH :=
    hU.neg.rexp
  have hp : ContinuousOn (fun z : SpatialPoint => Pr d (insertTime 0 z)) spatialH :=
    (slicePr_continuous1191 d).continuousOn
  have hq : ContinuousOn (fun z : SpatialPoint => Pi d (insertTime 0 z)) spatialH :=
    (slicePi_continuous1191 d).continuousOn
  have hg0 := sliceGradient_continuousOn1191 d hs 0
  have hg1 := sliceGradient_continuousOn1191 d hs 1
  have hg2 := sliceGradient_continuousOn1191 d hs 2
  simp only [KerRealEvenSixNormalForm1177.potentialRows2]
  repeat' first
    | exact continuousOn_const
    | refine ContinuousOn.matrixVecCons ?_ ?_
    | fun_prop

theorem outputTable_continuous1191 (b : Fin 8) (k : Fin 3) :
    Continuous fun r : Fin 12 → ℝ => KerRealEvenSixRawRows1174.outputTableEven6 r b k := by
  unfold KerRealEvenSixRawRows1174.outputTableEven6
  repeat' (first
    | exact continuous_apply _
    | exact continuous_const
    | refine continuous_if_const _ (fun _ => ?_) (fun _ => ?_))

theorem matrix_continuousOn1191 (d : Data) (hs : KWMinimumTarget.ScalarData d) :
    ContinuousOn (fun z => KerRealEvenSixNormalForm1177.potentialMatrix2 d z) spatialH := by
  have hrows := rows_continuousOn1191 d hs
  refine continuousOn_pi.mpr fun bk => continuousOn_pi.mpr fun k => ?_
  have hcol : ContinuousOn (fun z => fun r : Fin 12 => KerRealEvenSixNormalForm1177.potentialRows2 d z r k)
      spatialH :=
    continuousOn_pi.mpr fun r =>
      (continuous_apply k).comp_continuousOn ((continuous_apply r).comp_continuousOn hrows)
  exact (outputTable_continuous1191 bk.1 bk.2).comp_continuousOn hcol

/-- The matrix-to-operator map of `potential2` (linear in finite dimension, hence continuous). -/
theorem matrixToCLM_continuous1191 :
    Continuous fun M : Matrix (Fin 8 × Fin 3) (Fin 6) ℝ =>
      (Matrix.toEuclideanLin M).toContinuousLinearMap := by
  let L : Matrix (Fin 8 × Fin 3) (Fin 6) ℝ →ₗ[ℝ]
      (KerRealEvenSixNormalForm1177.E6 →L[ℝ] KerRealEvenSixNormalForm1177.O24) :=
    (LinearMap.toContinuousLinearMap.toLinearMap).comp
      (Matrix.toEuclideanLin (m := Fin 8 × Fin 3) (n := Fin 6) (𝕜 := ℝ)).toLinearMap
  exact LinearMap.continuous_of_finiteDimensional L

theorem V2_continuousOn1191 (d : Data) (hs : KWMinimumTarget.ScalarData d) :
    ContinuousOn (V2 d) spatialH := by
  have hpot : ContinuousOn (fun z => KerRealEvenSixNormalForm1177.potential2 d z) spatialH :=
    matrixToCLM_continuous1191.comp_continuousOn (matrix_continuousOn1191 d hs)
  exact continuousOn_const.clm_comp hpot

/-! ## SA6 -/

theorem rescaled_continuousOn1191 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (c : SpatialPoint) (hc : 0 < c 2) :
    ContinuousOn (fun q : KerRealE1SymbolBridge924.Z => (c 2 / 4) • V2 d (c + (c 2 / 4) • q))
      (KerRealLocalSystem974.ball908 0 1) := by
  have hA : Continuous fun q : KerRealE1SymbolBridge924.Z => c + (c 2 / 4) • q :=
    continuous_const.add (continuous_const.smul continuous_id)
  exact ((V2_continuousOn1191 d hs).comp hA.continuousOn (whitney_mapsTo1191 c hc)).const_smul (c 2 / 4)

/-- Contract unit SA6 (`KerRealSeamAPort1186.SA6_stmt`, contract src :131-134), verbatim body. -/
theorem seamA_SA6_rescaledMeasurable1191 :
    ∀ d : Data, KWMinimumTarget.ScalarData d → ∀ c : SpatialPoint, 0 < c 2 →
      AEStronglyMeasurable (fun q : KerRealE1SymbolBridge924.Z => (c 2 / 4) • V2 d (c + (c 2 / 4) • q))
        (volume.restrict (KerRealLocalSystem974.ball908 0 1)) := by
  intro d hs c hc
  exact (rescaled_continuousOn1191 d hs c hc).aestronglyMeasurable
    (isOpen_ball908_1191 0 1).measurableSet

end KerRealSeamARescaledMeasurable1191
