import KerRealEvenSixConjugatedRows1233
import KerRealEvenSixVerticalUpgrade1161
import KerRealEvenSixElimination1231
import KerRealMixedPartials186

/-! P5 (HorizontalVerticalZero1224) without the unused `hd : ValidData d` binder:
the horizontal reconstruction defect has zero literal axis-2 line derivative on `spatialH`.
Route (frozen plan kernel/199/J3): split the line derivative, commute the mixed partials
(`scd_comm186`), replace `∂2 Φ` by the vertical identity of 1161 along horizontal lines,
and close with the guarded conjugated rows 18 and 15 of 1233. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealEvenSixHorizontalVertical186
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

/-- A function smooth on the open half-space has, at an interior point, the literal
coordinate-line derivative `spatialCoordDeriv` as an honest `HasDerivAt` along the line. -/
theorem line_hasDeriv {g : SpatialPoint → ℝ}
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) (j : Fin 3) :
    HasDerivAt (fun t => g (Function.update z j t)) (spatialCoordDeriv g z j) (z j) := by
  have hgz : DifferentiableAt ℝ g z :=
    (hg.contDiffAt (KerRealDefectCalculus1227.spatialH_open.mem_nhds hz)).differentiableAt
      (by simp)
  have hl : DifferentiableAt ℝ (Function.update z j) (z j) :=
    (contDiff_update (𝕜 := ℝ) (∞ : WithTop ℕ∞) z j).contDiffAt.differentiableAt (by norm_num)
  have hgz' : DifferentiableAt ℝ g (Function.update z j (z j)) := by
    simpa only [Function.update_eq_self] using hgz
  exact (hgz'.comp (z j) hl).hasDerivAt

/-- Two functions agreeing on `spatialH` have the same literal line derivative in any
horizontal axis `j ≠ 2` at a point of `spatialH`: the whole line stays in `spatialH`. -/
theorem scd_congr_horizontal {F G : SpatialPoint → ℝ}
    (hFG : ∀ q ∈ spatialH, F q = G q)
    (z : SpatialPoint) (hz : z ∈ spatialH) (j : Fin 3) (hj : (2 : Fin 3) ≠ j) :
    spatialCoordDeriv F z j = spatialCoordDeriv G z j := by
  unfold spatialCoordDeriv
  congr 1
  funext t
  apply hFG
  show 0 < Function.update z j t 2
  rw [Function.update_of_ne hj]
  exact hz

theorem horizontal_vertical_zero186 (hp : PrimitiveFubini) (d : Data)
    (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 2 f)) z = 0)
    (hphi : PairSmooth (phi f)) :
    KerRealEvenSixElimination1231.VerticalZero
      (KerRealEvenSixDefectSmoothness1227.horizontalDefect f) := by
  intro z hz k
  have hc := KerRealDefectCalculus1227.co_smooth hf
  have hP := KerRealDefectCalculus1227.pair_component_smooth hphi
  have hS : ∀ (k : Fin 2) (j : Fin 3), ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun q => spatialCoordDeriv (fun p => phi f p k) q j) spatialH :=
    fun k j => KerRealDefectCalculus1227.scd_smooth (hP k) j
  have hV := KerRealEvenSixVerticalUpgrade1161.phi_vertical_of_pairSmooth hp f hf hE hphi
  -- ∂2 Φ0 = co 2 3 and ∂2 Φ1 = co 2 2 on all of spatialH (components of the 1161 identity)
  have hV0 : ∀ q ∈ spatialH, spatialCoordDeriv (fun p => phi f p 0) q 2 = co 2 3 f q := by
    intro q hq
    exact congrArg (fun v : PairValue => v 0) (hV q hq)
  have hV1 : ∀ q ∈ spatialH, spatialCoordDeriv (fun p => phi f p 1) q 2 = co 2 2 f q := by
    intro q hq
    exact congrArg (fun v : PairValue => v 1) (hV q hq)
  -- mixed partials commute (accepted J2 supplier)
  have hM : ∀ (k : Fin 2) (j : Fin 3),
      spatialCoordDeriv (fun q => spatialCoordDeriv (fun p => phi f p k) q j) z 2 =
        spatialCoordDeriv (fun q => spatialCoordDeriv (fun p => phi f p k) q 2) z j :=
    fun k j => KerRealMixedPartials186.scd_comm186 (fun p => phi f p k) (hP k) z hz j 2
  have e01 : spatialCoordDeriv (fun q => spatialCoordDeriv (fun p => phi f p 0) q 1) z 2 =
      spatialCoordDeriv (co 2 3 f) z 1 :=
    (hM 0 1).trans (scd_congr_horizontal hV0 z hz 1 (by decide))
  have e10 : spatialCoordDeriv (fun q => spatialCoordDeriv (fun p => phi f p 1) q 0) z 2 =
      spatialCoordDeriv (co 2 2 f) z 0 :=
    (hM 1 0).trans (scd_congr_horizontal hV1 z hz 0 (by decide))
  have e00 : spatialCoordDeriv (fun q => spatialCoordDeriv (fun p => phi f p 0) q 0) z 2 =
      spatialCoordDeriv (co 2 3 f) z 0 :=
    (hM 0 0).trans (scd_congr_horizontal hV0 z hz 0 (by decide))
  have e11 : spatialCoordDeriv (fun q => spatialCoordDeriv (fun p => phi f p 1) q 1) z 2 =
      spatialCoordDeriv (co 2 2 f) z 1 :=
    (hM 1 1).trans (scd_congr_horizontal hV1 z hz 1 (by decide))
  -- guarded conjugated rows 18 and 15 at the same d, f, z
  obtain ⟨r18, r15, -, -⟩ :=
    KerRealEvenSixConjugatedRows1233.conjugated_rows1233 d hs f hf hker z hz
  fin_cases k
  · -- component 0: co20 − (∂1Φ0 + ∂0Φ1)
    have h0 : spatialCoordDeriv
        (fun q => KerRealEvenSixDefectSmoothness1227.horizontalDefect f q 0) z 2 =
        spatialCoordDeriv (co 2 0 f) z 2 -
          (spatialCoordDeriv (fun q => spatialCoordDeriv (fun p => phi f p 0) q 1) z 2 +
            spatialCoordDeriv (fun q => spatialCoordDeriv (fun p => phi f p 1) q 0) z 2) :=
      ((line_hasDeriv (hc 2 0) z hz 2).sub
        ((line_hasDeriv (hS 0 1) z hz 2).add (line_hasDeriv (hS 1 0) z hz 2))).deriv
    refine h0.trans ?_
    rw [e01, e10]
    linarith
  · -- component 1: co21 − (−∂0Φ0 + ∂1Φ1)
    have h1 : spatialCoordDeriv
        (fun q => KerRealEvenSixDefectSmoothness1227.horizontalDefect f q 1) z 2 =
        spatialCoordDeriv (co 2 1 f) z 2 -
          (-spatialCoordDeriv (fun q => spatialCoordDeriv (fun p => phi f p 0) q 0) z 2 +
            spatialCoordDeriv (fun q => spatialCoordDeriv (fun p => phi f p 1) q 1) z 2) :=
      ((line_hasDeriv (hc 2 1) z hz 2).sub
        ((line_hasDeriv (hS 0 0) z hz 2).neg.add (line_hasDeriv (hS 1 1) z hz 2))).deriv
    refine h1.trans ?_
    rw [e00, e11]
    linarith

end KerRealEvenSixHorizontalVertical186
