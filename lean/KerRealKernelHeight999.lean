import KerRealScaledPotential997
import KerRealOriginalPotentialNorm988
import KerRealLocalSystem974
import KerRealAffineDerivative995
import KerRealAffineVolume995
import KerRealLocalHardy995
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation MeasureTheory Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealKernelHeight999

abbrev Four908 := EuclideanSpace ℝ (Fin 4)
noncomputable def ball908 (c : SpatialPoint) (R : ℝ) : Set SpatialPoint :=
  {z | 0 < R ∧ (∑ j : Fin 3, (z j-c j)^2) < R^2}
noncomputable def u908 (d : Data) (z : SpatialPoint) : ℝ := U d (insertTime 0 z)
noncomputable def lap908 (b : SpatialPoint → ℝ) (z : SpatialPoint) : ℝ :=
  ∑ j : Fin 3, spatialCoordDeriv (fun q => spatialCoordDeriv b q j) z j
noncomputable def gradSq908 (b : SpatialPoint → ℝ) (z : SpatialPoint) : ℝ :=
  ∑ j : Fin 3, (spatialCoordDeriv b z j)^2
noncomputable def coeff908 (f : Field) (z : SpatialPoint) : Four908 :=
  (WithLp.equiv 2 _).symm (fun k => co 3 k.val f z)
noncomputable def hardy908 (f : Field) : ℝ :=
  Real.sqrt (∫ z, ‖coeff908 f z‖^2 / (z 2)^2 ∂spatialMeasure)
noncomputable def loIntegrand908 (d : Data) (f : Field) (z : SpatialPoint) : PairValue :=
  weight d z • pair (co 3 2 f z) (-co 3 3 f z)
noncomputable def principal908 (F : SpatialPoint → Four908) (z : SpatialPoint) : Four908 :=
  (WithLp.equiv 2 _).symm ![
    spatialCoordDeriv (fun q => F q 0) z 0 + spatialCoordDeriv (fun q => F q 1) z 1 + spatialCoordDeriv (fun q => F q 2) z 2,
    spatialCoordDeriv (fun q => F q 0) z 1 - spatialCoordDeriv (fun q => F q 1) z 0 - spatialCoordDeriv (fun q => F q 3) z 2,
    spatialCoordDeriv (fun q => F q 1) z 2 - spatialCoordDeriv (fun q => F q 2) z 1 - spatialCoordDeriv (fun q => F q 3) z 0,
    spatialCoordDeriv (fun q => F q 0) z 2 - spatialCoordDeriv (fun q => F q 2) z 0 + spatialCoordDeriv (fun q => F q 3) z 1]


/-! Proof of the frozen header below. Every bridge between same-named supplier objects
(`ball908`, `coeff908`, `hardy908`, `principal908`, `gradSq908`, `u985`/`scalarOnSlice`) is
definitional unfolding of token-identical bodies; no supplier statement is altered. -/

theorem spatialH_open999 : IsOpen spatialH := by
  show IsOpen {z : SpatialPoint | (fun _ : SpatialPoint => (0 : ℝ)) z < (fun z : SpatialPoint => z 2) z}
  exact isOpen_lt continuous_const (continuous_apply 2)

theorem zero_mem_half999 : (0 : SpatialPoint) ∈ KerRealLocalSystem974.ball908 0 (1/2) := by
  show (0 : ℝ) < 1/2 ∧ (∑ j : Fin 3, ((0 : SpatialPoint) j - (0 : SpatialPoint) j)^2) < (1/2)^2
  refine ⟨by norm_num, ?_⟩
  simp

theorem quarter_mem999 (c q : SpatialPoint) (hc : 0 < c 2)
    (hq : q ∈ KerRealLocalSystem974.ball908 0 1) :
    c + (c 2 / 4) • q ∈ KerRealP7InteriorGradient915.ball908 c (c 2 / 4) := by
  rw [← KerRealQuarterHeightGeometry988.quarter_ball_image988 c hc]
  exact Set.mem_image_of_mem (fun z : SpatialPoint => c + (c 2 / 4) • z) hq

theorem quarter_pos999 (c q : SpatialPoint) (hc : 0 < c 2)
    (hq : q ∈ KerRealLocalSystem974.ball908 0 1) :
    c + (c 2 / 4) • q ∈ spatialH := by
  have h := (KerRealQuarterHeightGeometry988.quarter_ball_height988 c _ hc
    (quarter_mem999 c q hc hq)).1
  show 0 < (c + (c 2 / 4) • q) 2
  linarith

/-- Guard 2 of 976: smoothness of the rescaled coefficient on the unit ball (916 + affine map). -/
theorem guard_smooth999 (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (c : SpatialPoint) (hc : 0 < c 2) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun q : SpatialPoint => coeff908 f (c + (c 2 / 4) • q))
      (KerRealLocalSystem974.ball908 0 1) := by
  have hA : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : SpatialPoint => c + (c 2 / 4) • q) :=
    contDiff_const.add (contDiff_id.const_smul (c 2 / 4))
  exact (KerRealProjectedHardy916.coeff_smooth916 f hf).comp hA.contDiffOn
    (fun q hq => quarter_pos999 c q hc hq)

/-- Guard 3 of 976: measurability of the scaled potential (accepted 997, same expression). -/
theorem guard_measurable999 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (c : SpatialPoint) (hc : 0 < c 2) :
    AEStronglyMeasurable
      (fun q : SpatialPoint => (c 2 / 4) •
        KerRealOriginalPotentialSystem985.potential985 d (c + (c 2 / 4) • q))
      ((volume : Measure SpatialPoint).restrict (KerRealLocalSystem974.ball908 0 1)) :=
  KerRealScaledPotential997.scaled_potential_aestronglyMeasurable997 d hs c hc

/-- Guard 4 of 976: genuine `IntegrableOn` (996h first conjunct, transported by 996v). -/
theorem guard_integrable999 (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z)
      spatialMeasure) (c : SpatialPoint) (hc : 0 < c 2) :
    IntegrableOn (fun q : SpatialPoint => ‖coeff908 f (c + (c 2 / 4) • q)‖^2)
      (KerRealLocalSystem974.ball908 0 1) volume :=
  (KerRealAffineVolume995.affine_integrableOn994 c hc (fun z => ‖coeff908 f z‖^2)).mpr
    (KerRealLocalHardy995.local_hardy995 f hf hE c hc).1

/-- Guard 5 of 976: the scaled potential is bounded by `CG/4` (988n + 919, `r = c 2/4`). -/
theorem guard_potential999 (d : Data) (CG : ℝ)
    (hgrad : ∀ c ∈ spatialH, ∀ z ∈ KerRealP7InteriorGradient915.ball908 c (c 2/4),
      Real.sqrt (KerRealP7InteriorGradient915.gradSq908
        (KerRealScalarLocalLaplacian912.scalarOnSlice d) z) ≤ CG / c 2)
    (c : SpatialPoint) (hc : 0 < c 2) :
    ∀ q ∈ KerRealLocalSystem974.ball908 0 1,
      ‖(c 2 / 4) • KerRealOriginalPotentialSystem985.potential985 d (c + (c 2 / 4) • q)‖
        ≤ CG / 4 := by
  intro q hq
  have hw := quarter_mem999 c q hc hq
  have h3 : ‖KerRealOriginalPotentialSystem985.potential985 d (c + (c 2 / 4) • q)‖ ≤ CG / c 2 :=
    (KerRealOriginalPotentialNorm988.potential_opNorm_le988 d (c + (c 2 / 4) • q)).trans
      (hgrad c hc _ hw)
  have hr : (0 : ℝ) ≤ c 2 / 4 := by positivity
  have hc' : c 2 ≠ 0 := hc.ne'
  calc ‖(c 2 / 4) • KerRealOriginalPotentialSystem985.potential985 d (c + (c 2 / 4) • q)‖
      ≤ ‖c 2 / 4‖ * ‖KerRealOriginalPotentialSystem985.potential985 d (c + (c 2 / 4) • q)‖ :=
        ContinuousLinearMap.opNorm_smul_le _ _
    _ = c 2 / 4 * ‖KerRealOriginalPotentialSystem985.potential985 d (c + (c 2 / 4) • q)‖ := by
        rw [Real.norm_of_nonneg hr]
    _ ≤ c 2 / 4 * (CG / c 2) := mul_le_mul_of_nonneg_left h3 hr
    _ = CG / 4 := by field_simp; ring

/-- Componentwise differentiability of the original coefficient on the open half-space (916). -/
theorem coeff_diff999 (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (w : SpatialPoint) (hw : w ∈ spatialH) (k : Fin 4) :
    DifferentiableAt ℝ (fun p => coeff908 f p k) w := by
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hk : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p => coeff908 f p k) spatialH :=
    (contDiffOn_piLp 2).mp (KerRealProjectedHardy916.coeff_smooth916 f hf) k
  exact (hk.differentiableOn h1).differentiableAt (spatialH_open999.mem_nhds hw)

/-- Guard 6 of 976: the rescaled system, from `hker` pointwise at every image point (995 + 985). -/
theorem guard_system999 (d : Data) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (c : SpatialPoint) (hc : 0 < c 2) :
    ∀ q ∈ KerRealLocalSystem974.ball908 0 1,
      KerRealLocalSystem974.principal908
          (fun q : SpatialPoint => coeff908 f (c + (c 2 / 4) • q)) q +
        ((c 2 / 4) • KerRealOriginalPotentialSystem985.potential985 d (c + (c 2 / 4) • q))
          (coeff908 f (c + (c 2 / 4) • q)) = 0 := by
  intro q hq
  have hw := quarter_pos999 c q hc hq
  have hr : (c 2 / 4) ≠ 0 := (by positivity : (0 : ℝ) < c 2 / 4).ne'
  have hP := KerRealAffineDerivative995.affine_principal995 c q (c 2 / 4) hr (coeff908 f)
    (fun k => coeff_diff999 f hf _ hw k)
  rw [KerRealAffineDerivative995.principal_body995,
    KerRealAffineDerivative995.principal_body995] at hP
  have hK : KerRealE1SymbolBridge924.principal (coeff908 f) (c + (c 2 / 4) • q) +
      KerRealOriginalPotentialSystem985.potential985 d (c + (c 2 / 4) • q)
        (coeff908 f (c + (c 2 / 4) • q)) = 0 :=
    (KerRealOriginalPotentialSystem985.hpt_zero_iff_system985 d f _).mp (hker _ hw)
  show KerRealE1SymbolBridge924.principal
      (fun q : SpatialPoint => coeff908 f (c + (c 2 / 4) • q)) q +
    ((c 2 / 4) • KerRealOriginalPotentialSystem985.potential985 d (c + (c 2 / 4) • q))
      (coeff908 f (c + (c 2 / 4) • q)) = 0
  rw [hP, ContinuousLinearMap.smul_apply, ← smul_add, hK, smul_zero]

/-- Radius/measure algebra at positive height: `√((r^3)⁻¹·I) ≤ 10 s^(-1/2) H` for `r = s/4`. -/
theorem scale_algebra999 (s I H : ℝ) (hs : 0 < s) (hH : 0 ≤ H)
    (hI : I ≤ (5 * s / 4)^2 * H^2) :
    Real.sqrt (((s / 4)^3)⁻¹ * I) ≤ 10 * s^(-(1/2:ℝ)) * H := by
  have ht : (s^(-(1/2:ℝ)))^2 = s⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num [Real.rpow_neg_one]
  have hs' : s ≠ 0 := hs.ne'
  have hJ : ((s / 4)^3)⁻¹ * I ≤ (10 * s^(-(1/2:ℝ)) * H)^2 := by
    calc ((s / 4)^3)⁻¹ * I ≤ ((s / 4)^3)⁻¹ * ((5 * s / 4)^2 * H^2) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
      _ = (10 * s^(-(1/2:ℝ)) * H)^2 := by
          rw [mul_pow, mul_pow, ht]
          field_simp
          ring
  calc Real.sqrt (((s / 4)^3)⁻¹ * I) ≤ Real.sqrt ((10 * s^(-(1/2:ℝ)) * H)^2) :=
        Real.sqrt_le_sqrt hJ
    _ = 10 * s^(-(1/2:ℝ)) * H := Real.sqrt_sq (by positivity)

theorem kernel_height_bound908 (d : Data) (hs : KWMinimumTarget.ScalarData d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Field),
      ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH →
      Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure →
      (∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) →
      ∀ z ∈ spatialH, ‖coeff908 f z‖ ≤ C * (z 2)^(-(1/2 : ℝ)) * hardy908 f := by
  obtain ⟨C1, hC1, hsys⟩ := KerRealLocalSystem974.local_system_bound908
  obtain ⟨CG, hCG, hgrad⟩ := KerRealScalarHeightGradient919.scalar_height_gradient908 d hs
  refine ⟨10 * C1 * (1 + CG / 4)^2, by positivity, ?_⟩
  intro f hf hE hker c hc
  have hc2 : 0 < c 2 := hc
  have key : ‖coeff908 f (c + (c 2 / 4) • (0 : SpatialPoint))‖ ≤ C1 * (1 + CG / 4)^2 *
      Real.sqrt (∫ q in KerRealAffineVolume995.ball908 0 1,
        (fun z => ‖coeff908 f z‖^2) (c + (c 2 / 4) • q)) :=
    hsys (fun q : SpatialPoint => coeff908 f (c + (c 2 / 4) • q))
      (fun q : SpatialPoint => (c 2 / 4) •
        KerRealOriginalPotentialSystem985.potential985 d (c + (c 2 / 4) • q))
      (CG / 4) (by positivity) (guard_smooth999 f hf c hc2) (guard_measurable999 d hs c hc2)
      (guard_integrable999 f hf hE c hc2) (guard_potential999 d CG hgrad c hc2)
      (guard_system999 d f hf hker c hc2) 0 zero_mem_half999
  rw [smul_zero, add_zero,
    KerRealAffineVolume995.affine_setIntegral994 c hc2 (fun z => ‖coeff908 f z‖^2)] at key
  have hsq := scale_algebra999 (c 2) _ (hardy908 f) hc2 (Real.sqrt_nonneg _)
    (KerRealLocalHardy995.local_hardy995 f hf hE c hc2).2
  calc ‖coeff908 f c‖ ≤ C1 * (1 + CG / 4)^2 * Real.sqrt (((c 2 / 4)^3)⁻¹ *
        ∫ z in KerRealLocalHardy995.ball908 c (c 2 / 4),
          ‖KerRealLocalHardy995.coeff908 f z‖^2 ∂volume) := key
    _ ≤ C1 * (1 + CG / 4)^2 * (10 * (c 2)^(-(1/2:ℝ)) * hardy908 f) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 10 * C1 * (1 + CG / 4)^2 * (c 2)^(-(1/2:ℝ)) * hardy908 f := by ring
end KerRealKernelHeight999
