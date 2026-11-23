import KerRealOddFourCurrent902
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
noncomputable section
namespace KerRealOddFourCurrent902
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWRegularityImports
open KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace

theorem spatialH_open : IsOpen spatialH :=
  isOpen_lt continuous_const (continuous_apply 2)

theorem coord_hasDeriv (F : SpatialPoint → ℝ)
    (hF : ContDiffOn ℝ (∞ : WithTop ℕ∞) F spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) (j : Fin 3) :
    HasDerivAt (fun t => F (Function.update z j t))
      (spatialCoordDeriv F z j) (z j) := by
  have hd := (hF.contDiffAt (spatialH_open.mem_nhds hz)).differentiableAt (by simp)
  have hu : DifferentiableAt ℝ F (Function.update z j (z j)) := by simpa using hd
  exact (hu.comp (z j) (hasDerivAt_update z j (z j)).differentiableAt).hasDerivAt

theorem decode_proj3 (f : Field) :
    decode (proj 3 f) =
      ((fun z => ![0, ![0, (Real.sqrt 2)⁻¹*co 3 0 f z, (Real.sqrt 2)⁻¹*co 3 1 f z],
        ![0, (Real.sqrt 2)⁻¹*co 3 1 f z, -(Real.sqrt 2)⁻¹*co 3 0 f z],
        ![0, (Real.sqrt 2)⁻¹*co 3 2 f z, (Real.sqrt 2)⁻¹*co 3 3 f z]]),
       (fun z => ![![0, -(Real.sqrt 2)⁻¹*co 3 3 f z, (Real.sqrt 2)⁻¹*co 3 2 f z],
         0, 0, 0])) := by
  apply Prod.ext
  · funext z i k
    change proj 3 f z (0,(i,k)) = _
    rw [proj3_expansion]
    fin_cases i <;> fin_cases k <;>
      simp [rt, a, b, KerRealAllSectorsZero804.e_apply,
        PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
        Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
  · funext z i k
    change proj 3 f z (1,(i,k)) = _
    rw [proj3_expansion]
    fin_cases i <;> fin_cases k <;>
      simp [rt, a, b, KerRealAllSectorsZero804.e_apply,
        PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
        Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem weight_coord (d : Data)
    (hu : ContDiffOn ℝ (∞ : WithTop ℕ∞) (weight d) spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) (j : Fin 3) :
    spatialCoordDeriv (weight d) z j = weight d z *
      KWStaticKWReconstruction.gradient (U d) j (insertTime 0 z) := by
  have hw := coord_hasDeriv (weight d) hu z hz j
  have hn : weight d z ≠ 0 := ne_of_gt (weight_pos d z)
  have hlog := hw.log (by simpa using hn)
  have he : (fun t => Real.log (weight d (Function.update z j t))) =
      (fun t => U d (insertTime 0 (Function.update z j t))) := by
    funext t
    exact Real.log_exp _
  rw [he] at hlog
  have hg : KWStaticKWReconstruction.gradient (U d) j (insertTime 0 z) =
      spatialCoordDeriv (weight d) z j / weight d z := by
    rw [KWStaticKWReconstruction.gradient, ← spatial_derivative_restrict]
    simpa only [spatialCoordDeriv, Function.update_eq_self] using hlog.deriv
  rw [hg]
  field_simp [hn]

theorem sliceJets_0 (A : SliceField) (z : SpatialPoint) (i : Fin 4) (k : Fin 3) :
    sliceJets A z 0 i k = 0 := rfl
theorem sliceJets_1 (A : SliceField) (z : SpatialPoint) (i : Fin 4) (k : Fin 3) :
    sliceJets A z 1 i k = spatialCoordDeriv (fun q => A q i k) z 0 := rfl
theorem sliceJets_2 (A : SliceField) (z : SpatialPoint) (i : Fin 4) (k : Fin 3) :
    sliceJets A z 2 i k = spatialCoordDeriv (fun q => A q i k) z 1 := rfl
theorem sliceJets_3 (A : SliceField) (z : SpatialPoint) (i : Fin 4) (k : Fin 3) :
    sliceJets A z 3 i k = spatialCoordDeriv (fun q => A q i k) z 2 := rfl

set_option maxHeartbeats 400000 in
theorem hpt_row1 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (0,1) = (Real.sqrt 2)⁻¹ *
      (spatialCoordDeriv (co 3 0 f) z 0 + spatialCoordDeriv (co 3 1 f) z 1 +
       spatialCoordDeriv (co 3 2 f) z 2 -
       KWStaticKWReconstruction.gradient (U d) 0 (insertTime 0 z)*co 3 0 f z -
       KWStaticKWReconstruction.gradient (U d) 1 (insertTime 0 z)*co 3 1 f z -
       KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z)*co 3 2 f z) := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail]
  <;> ring

set_option maxHeartbeats 400000 in
theorem hpt_row2 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (0,2) = -(Real.sqrt 2)⁻¹ *
      (spatialCoordDeriv (co 3 0 f) z 1 - spatialCoordDeriv (co 3 1 f) z 0 -
       spatialCoordDeriv (co 3 3 f) z 2 -
       KWStaticKWReconstruction.gradient (U d) 1 (insertTime 0 z)*co 3 0 f z +
       KWStaticKWReconstruction.gradient (U d) 0 (insertTime 0 z)*co 3 1 f z +
       KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z)*co 3 3 f z) := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem inv_weight_coord (d : Data)
    (hu : ContDiffOn ℝ (∞ : WithTop ℕ∞) (weight d) spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) (j : Fin 3) :
    spatialCoordDeriv (fun q => (weight d q)⁻¹) z j =
      -(weight d z)⁻¹ * KWStaticKWReconstruction.gradient (U d) j (insertTime 0 z) := by
  have hn : weight d z ≠ 0 := ne_of_gt (weight_pos d z)
  have hh := ((coord_hasDeriv (weight d) hu z hz j).inv (by simpa using hn)).deriv
  simp only [Function.update_eq_self] at hh
  change spatialCoordDeriv (fun q => (weight d q)⁻¹) z j = _ at hh
  rw [hh, weight_coord d hu z hz j]
  field_simp [hn]
  <;> ring

set_option maxHeartbeats 400000 in
theorem divergence_formula (d : Data) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hpsi : PairSmooth (psi d f))
    (hu : ContDiffOn ℝ (∞ : WithTop ℕ∞) (weight d) spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    divergence (j4 d f) z = (weight d z)⁻¹ * (
      co 3 0 f z * (spatialCoordDeriv (fun q => psi d f q 0) z 0 +
        spatialCoordDeriv (fun q => psi d f q 1) z 1) +
      co 3 1 f z * (spatialCoordDeriv (fun q => psi d f q 0) z 1 -
        spatialCoordDeriv (fun q => psi d f q 1) z 0) +
      co 3 2 f z * spatialCoordDeriv (fun q => psi d f q 0) z 2 -
      co 3 3 f z * spatialCoordDeriv (fun q => psi d f q 1) z 2 +
      psi d f z 0 * (spatialCoordDeriv (co 3 0 f) z 0 +
        spatialCoordDeriv (co 3 1 f) z 1 + spatialCoordDeriv (co 3 2 f) z 2 -
        KWStaticKWReconstruction.gradient (U d) 0 (insertTime 0 z)*co 3 0 f z -
        KWStaticKWReconstruction.gradient (U d) 1 (insertTime 0 z)*co 3 1 f z -
        KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z)*co 3 2 f z) +
      psi d f z 1 * (spatialCoordDeriv (co 3 0 f) z 1 -
        spatialCoordDeriv (co 3 1 f) z 0 - spatialCoordDeriv (co 3 3 f) z 2 -
        KWStaticKWReconstruction.gradient (U d) 1 (insertTime 0 z)*co 3 0 f z +
        KWStaticKWReconstruction.gradient (U d) 0 (insertTime 0 z)*co 3 1 f z +
        KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z)*co 3 3 f z)) := by
  have hi (j : Fin 3) := coord_hasDeriv (fun q => (weight d q)⁻¹)
    (hu.inv (fun q _ => ne_of_gt (weight_pos d q))) z hz j
  have hp (k : Fin 2) (j : Fin 3) := coord_hasDeriv
    (fun q => psi d f q k) ((contDiffOn_piLp 2).mp hpsi k) z hz j
  have hc (k : Nat) (j : Fin 3) := coord_hasDeriv (co 3 k f) (co_smooth 3 k f hf) z hz j
  have h0 := ((hi 0).mul (((hp 0 0).mul (hc 0 0)).sub ((hp 1 0).mul (hc 1 0)))).deriv
  have h1 := ((hi 1).mul (((hp 0 1).mul (hc 1 1)).add ((hp 1 1).mul (hc 0 1)))).deriv
  have h2 := ((hi 2).mul (((hp 0 2).mul (hc 2 2)).sub ((hp 1 2).mul (hc 3 2)))).deriv
  simp only [Function.update_eq_self] at h0 h1 h2
  change spatialCoordDeriv (fun q => j4 d f q 0) z 0 = _ at h0
  change spatialCoordDeriv (fun q => j4 d f q 1) z 1 = _ at h1
  change spatialCoordDeriv (fun q => j4 d f q 2) z 2 = _ at h2
  simp only [divergence, Fin.sum_univ_succ]
  change spatialCoordDeriv (fun q => j4 d f q 0) z 0 +
    (spatialCoordDeriv (fun q => j4 d f q 1) z 1 +
      (spatialCoordDeriv (fun q => j4 d f q 2) z 2 + 0)) = _
  rw [h0, h1, h2, inv_weight_coord d hu z hz 0,
    inv_weight_coord d hu z hz 1, inv_weight_coord d hu z hz 2]
  ring

theorem odd4_current796
    (d : Data) (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hpsi : PairSmooth (psi d f))
    (hvert : ∀ z ∈ spatialH, pairDerivative (psi d f) 2 z =
      weight d z • pair (co 3 2 f z) (-co 3 3 f z))
    (hhor : ∀ z ∈ spatialH,
      pairDerivative (psi d f) 0 z 0 + pairDerivative (psi d f) 1 z 1 = weight d z*co 3 0 f z ∧
      pairDerivative (psi d f) 1 z 0 - pairDerivative (psi d f) 0 z 1 = weight d z*co 3 1 f z)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (hu : ContDiffOn ℝ (∞ : WithTop ℕ∞) (weight d) spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (j4 d f) spatialH ∧
      ∀ z ∈ spatialH, divergence (j4 d f) z = density 3 f z ∧
        ‖j4 d f z‖ ≤ ‖(weight d z)⁻¹ • psi d f z‖*‖proj 3 f z‖ := by
  refine ⟨j4_smooth d f hf hpsi hu, ?_⟩
  intro z hz
  refine ⟨?_, j4_norm d f z⟩
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have h1 : Hpt d (decode (proj 3 f)) z (0,1) = 0 := by
    simpa using congrArg (fun v : KWA3OutputL2.OutputValue => v (0,1)) (hker z hz)
  have h2 : Hpt d (decode (proj 3 f)) z (0,2) = 0 := by
    simpa using congrArg (fun v : KWA3OutputL2.OutputValue => v (0,2)) (hker z hz)
  rw [hpt_row1] at h1
  rw [hpt_row2] at h2
  have hO1 := (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hs)
  have hO2 := (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr (inv_ne_zero hs))
  have hh0 := (hhor z hz).1
  have hh1 := (hhor z hz).2
  change spatialCoordDeriv (fun q => psi d f q 0) z 0 +
    spatialCoordDeriv (fun q => psi d f q 1) z 1 = weight d z * co 3 0 f z at hh0
  change spatialCoordDeriv (fun q => psi d f q 0) z 1 -
    spatialCoordDeriv (fun q => psi d f q 1) z 0 = weight d z * co 3 1 f z at hh1
  have hv0 := congrArg (fun v : PairValue => v 0) (hvert z hz)
  have hv1 := congrArg (fun v : PairValue => v 1) (hvert z hz)
  change spatialCoordDeriv (fun q => psi d f q 0) z 2 = weight d z * co 3 2 f z at hv0
  change spatialCoordDeriv (fun q => psi d f q 1) z 2 = weight d z * (-co 3 3 f z) at hv1
  rw [divergence_formula d f hf hpsi hu z hz, hO1, hO2, hh0, hh1, hv0, hv1]
  unfold density
  rw [proj3_norm_sq]
  field_simp [ne_of_gt (weight_pos d z)]
  <;> ring

end KerRealOddFourCurrent902

namespace KerRealOddFourCurrentConsumer902
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation MeasureTheory
open KWA3SliceCore KWRegularityImports
open scoped ContDiff ENNReal Topology

theorem odd4_eliminate
    (hdiv : DivergenceCutoff) (hn : NonnegativeZero)
    (d : Data) (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hpsi : PairSmooth (psi d f))
    (hvert : ∀ z ∈ spatialH, pairDerivative (psi d f) 2 z =
      weight d z • pair (co 3 2 f z) (-co 3 3 f z))
    (hhor : ∀ z ∈ spatialH,
      pairDerivative (psi d f) 0 z 0 + pairDerivative (psi d f) 1 z 1 = weight d z*co 3 0 f z ∧
      pairDerivative (psi d f) 1 z 0 - pairDerivative (psi d f) 0 z 1 = weight d z*co 3 1 f z)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (hu : ContDiffOn ℝ (∞ : WithTop ℕ∞) (weight d) spatialH)
    (hL : MemLp (proj 3 f) 2 spatialMeasure)
    (hb : BottomFlux (j4 d f)) (ho : OuterFlux (j4 d f))
    (hbi : ∀ L : ℝ, 0 < L → ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → e < e0 →
      IntegrableOn (fun z => |j4 d f z 2|) (bottomStrip e L) spatialMeasure)
    (hoi : ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L →
      IntegrableOn (fun z => ‖j4 d f z‖) (outerShell L) spatialMeasure) :
    proj 3 f =ᵐ[spatialMeasure] 0 := by
  have hc := KerRealOddFourCurrent902.odd4_current796 d f hf hpsi hvert hhor hker hu
  exact KerRealSectorCurrentElimination899.sector_from_current796 hdiv hn 3 f (j4 d f)
    hL hc.1 (fun z hz => (hc.2 z hz).1) hb ho hbi hoi

end KerRealOddFourCurrentConsumer902
