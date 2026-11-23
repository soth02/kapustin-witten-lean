import KerRealJoinObjects796

/-!
# J10 seam (b) unit U4a (1186): the height-`y` slice data and `g1` are C^∞ on `ℝ²`

For a field `f` smooth on the open half-space `spatialH = {z | 0 < z 2}` and a height `y > 0`, the slice map
`q ↦ ![q 0, q 1, y]` is smooth and lands in `spatialH`, so `f` restricted to the slice is smooth
(`ContDiffOn.comp_contDiff`). Each coefficient `co 2 k f z = ⟪f z, (sectorBasis 2)[k]?.getD 0⟫` is the inner product
with a fixed vector, hence smooth on the slice. `cplxG a b = (a ∘ toR2 + I · b ∘ toR2) / 2` is then smooth on `ℂ`.
Every helper is generic in the smoothness exponent `n : WithTop ℕ∞`; the target instantiates `n = ↑(⊤ : ℕ∞)`.
`toR2` and `cplxG` restate verbatim the premise-free definitions of the 1183 contract (src :54-63); this module does
not import that contract.
-/

set_option autoImplicit false

namespace KerRealSeamBSliceSmooth1186

open KWJoinObjects796 KWA3StaticSlices KWA3SliceCore

/-- The `ℝ² = ℂ` identification `ζ = x + i w ↦ ![x, w]` (verbatim 1183 contract `toR2`). -/
noncomputable def toR2 (w : ℂ) : Fin 2 → ℝ := ![w.re, w.im]

/-- `g1 = (A + i B)/2` transported to `ℂ` (verbatim 1183 contract `cplxG`). -/
noncomputable def cplxG (a b : (Fin 2 → ℝ) → ℝ) (w : ℂ) : ℂ :=
  ((a (toR2 w) : ℂ) + Complex.I * (b (toR2 w) : ℂ)) / 2

/-- The height-`y` slice map `q ↦ ![q 0, q 1, y]` is smooth (affine), for every exponent. -/
theorem sliceMap_contDiff1186 {n : WithTop ℕ∞} (y : ℝ) :
    ContDiff ℝ n (fun q : Fin 2 → ℝ => (![q 0, q 1, y] : SpatialPoint)) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff
  · exact contDiff_const

/-- For `y > 0` the slice map lands in the open half-space `spatialH`. -/
theorem sliceMap_mem1186 (y : ℝ) (hy : 0 < y) (q : Fin 2 → ℝ) :
    (![q 0, q 1, y] : SpatialPoint) ∈ spatialH := by
  show (0 : ℝ) < (![q 0, q 1, y] : SpatialPoint) 2
  exact hy

/-- `f` restricted to the height-`y` slice is smooth on `ℝ²`. -/
theorem fieldSlice_contDiff1186 {n : WithTop ℕ∞} (f : Field) (hf : ContDiffOn ℝ n f spatialH) (y : ℝ)
    (hy : 0 < y) : ContDiff ℝ n (fun q : Fin 2 → ℝ => f (![q 0, q 1, y] : SpatialPoint)) :=
  hf.comp_contDiff (sliceMap_contDiff1186 y) (sliceMap_mem1186 y hy)

/-- Each slice coefficient `q ↦ co 2 k f (![q 0, q 1, y])` is smooth on `ℝ²` (inner product with a fixed vector). -/
theorem coSlice_contDiff1186 {n : WithTop ℕ∞} (f : Field) (hf : ContDiffOn ℝ n f spatialH) (y : ℝ)
    (hy : 0 < y) (k : ℕ) :
    ContDiff ℝ n (fun q : Fin 2 → ℝ => co 2 k f (![q 0, q 1, y] : SpatialPoint)) := by
  have h1 := fieldSlice_contDiff1186 f hf y hy
  unfold co
  exact h1.inner ℝ contDiff_const

/-- `toR2 : ℂ → ℝ²` is smooth (real-linear). -/
theorem toR2_contDiff1186 {n : WithTop ℕ∞} : ContDiff ℝ n toR2 := by
  unfold toR2
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff
  · exact Complex.imCLM.contDiff

/-- `cplxG a b` is smooth on `ℂ` when `a` and `b` are smooth on `ℝ²`. -/
theorem cplxG_contDiff1186 {n : WithTop ℕ∞} {a b : (Fin 2 → ℝ) → ℝ} (ha : ContDiff ℝ n a)
    (hb : ContDiff ℝ n b) : ContDiff ℝ n (cplxG a b) := by
  have hA : ContDiff ℝ n (fun w : ℂ => (a (toR2 w) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (ha.comp toR2_contDiff1186)
  have hB : ContDiff ℝ n (fun w : ℂ => (b (toR2 w) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hb.comp toR2_contDiff1186)
  have hsum : ContDiff ℝ n (fun w : ℂ => (a (toR2 w) : ℂ) + Complex.I * (b (toR2 w) : ℂ)) :=
    hA.add (contDiff_const.mul hB)
  unfold cplxG
  exact hsum.div_const 2

/-- U4a (1186): the height-`y` slice data are C^∞ on `ℝ²`, and so is `g1 = cplxG (A(·,y)) (B(·,y))`. -/
theorem seamB_sliceSmooth1186 (f : KWJoinObjects796.Field) (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f KWA3SliceCore.spatialH) (y : ℝ)
    (hy : 0 < y) :
    (∀ k : ℕ, ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q : Fin 2 → ℝ => KWJoinObjects796.co 2 k f (![q 0, q 1, y] : KWA3StaticSlices.SpatialPoint))) ∧
    ContDiff ℝ (↑(⊤ : ℕ∞)) (cplxG (fun q => KWJoinObjects796.co 2 0 f (![q 0, q 1, y] : KWA3StaticSlices.SpatialPoint))
      (fun q => KWJoinObjects796.co 2 1 f (![q 0, q 1, y] : KWA3StaticSlices.SpatialPoint))) :=
  ⟨fun k => coSlice_contDiff1186 f hf y hy k,
    cplxG_contDiff1186 (coSlice_contDiff1186 f hf y hy 0) (coSlice_contDiff1186 f hf y hy 1)⟩

end KerRealSeamBSliceSmooth1186
