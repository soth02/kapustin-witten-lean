import KerRealEvenSixReconstruct186
import KerRealEvenSixNorm203
import KerRealEvenSixPrimitiveLaplacian209
import KerRealEvenSixSubharmonic209
import KerRealEvenSixPhiWeighted209
import KerRealWeightedHalfspaceVanishing1168
import KerRealEvenSixJeBound203

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealEvenSixFieldZeroEnergy209
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open KerRealSubharmonicCalculus1153
open scoped ContDiff ENNReal Topology

theorem kre6_field_zero_energy209
    (hb : BottomTrace) (hp : PrimitiveFubini) (hz : ZeroVerticalConstant)
    (d : Data) (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 2 f)) z = 0) :
    proj 2 f =ᵐ[spatialMeasure] 0 := by
  obtain ⟨hphi, hrec⟩ := KerRealEvenSixReconstruct186.even6_reconstruct186 hb hp hz d hd hs f hf hE hker
  have hsub : ∀ z ∈ spatialH, 0 ≤ KWCoordinateLaplacian.laplacian
      (fun p => ‖phi f ![p.1, p.2.1, p.2.2]‖^2) (z 0, z 1, z 2) := by
    intro z hz
    have h0 := KerRealEvenSixPrimitiveLaplacian209.phi_laplacian209 d f hf hphi hker hrec z hz 0
    have h1 := KerRealEvenSixPrimitiveLaplacian209.phi_laplacian209 d f hf hphi hker hrec z hz 1
    have hsum : 0 ≤ phi f z 0 * (D 0 (D 0 (fun q => phi f q 0)) z +
        D 1 (D 1 (fun q => phi f q 0)) z + D 2 (D 2 (fun q => phi f q 0)) z) +
        phi f z 1 * (D 0 (D 0 (fun q => phi f q 1)) z +
        D 1 (D 1 (fun q => phi f q 1)) z + D 2 (D 2 (fun q => phi f q 1)) z) := by
      rw [h0, h1]
      have he : phi f z 0 * (2 * ((weight d z)⁻¹)^2 * ((polyP d z)^2 + (polyQ z)^2) * phi f z 0) +
          phi f z 1 * (2 * ((weight d z)⁻¹)^2 * ((polyP d z)^2 + (polyQ z)^2) * phi f z 1) =
          (2 * ((weight d z)⁻¹)^2 * ((polyP d z)^2 + (polyQ z)^2)) *
          ((phi f z 0)^2 + (phi f z 1)^2) := by ring
      rw [he]
      positivity
    simpa only [KerRealEvenSixJeBound203.pairValue_norm_sq] using
      KerRealEvenSixSubharmonic209.sum_sq_subharmonic209
        (fun q => phi f q 0) (fun q => phi f q 1)
        (KerRealDefectCalculus1227.pair_component_smooth hphi 0)
        (KerRealDefectCalculus1227.pair_component_smooth hphi 1) z hz hsum
  have hzero := KerRealWeightedHalfspaceVanishing1168.scalar_weighted_halfspace_liouville1140
    (fun z => ‖phi f z‖^2) ((hphi.norm_sq ℝ).of_le (by decide))
    (fun _ _ => sq_nonneg _) hsub
    (KerRealEvenSixPhiWeighted209.phi_weighted_integrable209 f hf hE)
  have hq : ∀ k : Fin 2, ∀ z ∈ spatialH, phi f z k = 0 := by
    intro k z hz
    have hv : phi f z = 0 := norm_eq_zero.mp (pow_eq_zero (hzero z hz))
    exact congrArg (fun v : PairValue => v k) hv
  have hD : ∀ (j : Fin 3) (z : SpatialPoint), z ∈ spatialH → ∀ k : Fin 2,
      pairDerivative (phi f) j z k = 0 := by
    intro j z hz k
    change spatialCoordDeriv (fun q => phi f q k) z j = 0
    rw [← D_eq _ (KerRealDefectCalculus1227.pair_component_smooth hphi k) z hz j]
    rw [D_congr _ (fun _ => 0) (hq k) j z hz]
    simp only [D, fderiv_const, ContinuousLinearMap.zero_apply]
    rfl
  have hpoint : ∀ z ∈ spatialH, proj 2 f z = 0 := by
    intro z hz
    have hr := hrec z hz
    have hc0 : co 2 0 f z = 0 := by simpa only [hD _ z hz, add_zero] using hr.1
    have hc1 : co 2 1 f z = 0 := by simpa only [hD _ z hz, neg_zero, add_zero] using hr.2.1
    have hc2 : co 2 2 f z = 0 := by simpa only [hD _ z hz] using hr.2.2.1
    have hc3 : co 2 3 f z = 0 := by simpa only [hD _ z hz] using hr.2.2.2.1
    have hc4 : co 2 4 f z = 0 := by simpa only [hq _ z hz, mul_zero, sub_self] using hr.2.2.2.2.1
    have hc5 : co 2 5 f z = 0 := by simpa only [hq _ z hz, mul_zero, add_zero] using hr.2.2.2.2.2
    apply norm_eq_zero.mp
    apply pow_eq_zero
    rw [KerRealEvenSixNorm203.proj2_norm_sq203, hc0, hc1, hc2, hc3, hc4, hc5]
    norm_num
  exact (ae_restrict_mem KerRealDefectCalculus1227.spatialH_open.measurableSet).mono hpoint

end KerRealEvenSixFieldZeroEnergy209
