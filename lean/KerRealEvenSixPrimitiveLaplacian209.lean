import KerRealEvenSixRawRows1174
import KerRealEvenSixPolynomialAdapter1226
import KerRealEvenSixDefectSmoothness1227
import KerRealSubharmonicCalculus1153

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealEvenSixPrimitiveLaplacian209
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

open KerRealSubharmonicCalculus1153

theorem phi_laplacian209 (d : Data) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hphi : PairSmooth (phi f))
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 2 f)) z = 0)
    (hrec : ∀ z ∈ spatialH,
      co 2 0 f z = pairDerivative (phi f) 1 z 0 + pairDerivative (phi f) 0 z 1 ∧
      co 2 1 f z = -pairDerivative (phi f) 0 z 0 + pairDerivative (phi f) 1 z 1 ∧
      co 2 2 f z = pairDerivative (phi f) 2 z 1 ∧
      co 2 3 f z = pairDerivative (phi f) 2 z 0 ∧
      co 2 4 f z = -Real.sqrt 2*(weight d z)⁻¹*(polyP d z*phi f z 0-polyQ z*phi f z 1) ∧
      co 2 5 f z = -Real.sqrt 2*(weight d z)⁻¹*(polyQ z*phi f z 0+polyP d z*phi f z 1))
    (z : SpatialPoint) (hz : z ∈ spatialH) (k : Fin 2) :
    KerRealSubharmonicCalculus1153.D 0
        (KerRealSubharmonicCalculus1153.D 0 (fun q => phi f q k)) z +
      KerRealSubharmonicCalculus1153.D 1
        (KerRealSubharmonicCalculus1153.D 1 (fun q => phi f q k)) z +
      KerRealSubharmonicCalculus1153.D 2
        (KerRealSubharmonicCalculus1153.D 2 (fun q => phi f q k)) z =
    2 * ((weight d z)⁻¹)^2 * ((polyP d z)^2 + (polyQ z)^2) * phi f z k := by
  have hp (k : Fin 2) := KerRealDefectCalculus1227.pair_component_smooth hphi k
  have pd (j : Fin 3) (q : SpatialPoint) (hq : q ∈ spatialH) (k : Fin 2) :
      pairDerivative (phi f) j q k = D j (fun t => phi f t k) q := by
    exact (D_eq _ (hp k) q hq j).symm
  have ha : ∀ q ∈ spatialH, co 2 0 f q =
      D 1 (fun t => phi f t 0) q + D 0 (fun t => phi f t 1) q := by
    intro q hq
    simpa only [pd _ q hq] using (hrec q hq).1
  have hb : ∀ q ∈ spatialH, co 2 1 f q =
      -D 0 (fun t => phi f t 0) q + D 1 (fun t => phi f t 1) q := by
    intro q hq
    simpa only [pd _ q hq] using (hrec q hq).2.1
  have hc : ∀ q ∈ spatialH, co 2 2 f q = D 2 (fun t => phi f t 1) q := by
    intro q hq
    simpa only [pd _ q hq] using (hrec q hq).2.2.1
  have hd : ∀ q ∈ spatialH, co 2 3 f q = D 2 (fun t => phi f t 0) q := by
    intro q hq
    simpa only [pd _ q hq] using (hrec q hq).2.2.2.1
  have da (i : Fin 3) : D i (co 2 0 f) z =
      D i (D 1 (fun t => phi f t 0)) z + D i (D 0 (fun t => phi f t 1)) z := by
    rw [D_congr _ _ ha i z hz, D_add _ _ (D_smooth _ (hp 0) 1) (D_smooth _ (hp 1) 0) i z hz]
  have db (i : Fin 3) : D i (co 2 1 f) z =
      -D i (D 0 (fun t => phi f t 0)) z + D i (D 1 (fun t => phi f t 1)) z := by
    rw [D_congr _ _ hb i z hz, D_add _ _ (D_smooth _ (hp 0) 0).neg (D_smooth _ (hp 1) 1) i z hz, D_neg]
  have dc := D_congr _ _ hc 2 z hz
  have dd := D_congr _ _ hd 2 z hz
  have rows := (KerRealEvenSixRawRows1174.hpt_eq_zero_iff_residualsEven6 d f z).mp (hker z hz)
  have r0 := rows 0
  have r21 := rows 11
  change spatialCoordDeriv (co 2 0 f) z 0 + spatialCoordDeriv (co 2 1 f) z 1 +
    spatialCoordDeriv (co 2 2 f) z 2 + 2 * (Real.sqrt 2)⁻¹ *
    Real.exp (-U d (insertTime 0 z)) *
    (Pr d (insertTime 0 z) * co 2 5 f z - KWTargetApproximation.Pi d (insertTime 0 z) * co 2 4 f z) = 0 at r0
  change -spatialCoordDeriv (co 2 0 f) z 1 + spatialCoordDeriv (co 2 1 f) z 0 -
    spatialCoordDeriv (co 2 3 f) z 2 - 2 * (Real.sqrt 2)⁻¹ *
    Real.exp (-U d (insertTime 0 z)) *
    (Pr d (insertTime 0 z) * co 2 4 f z + KWTargetApproximation.Pi d (insertTime 0 z) * co 2 5 f z) = 0 at r21
  obtain ⟨hP, hQ⟩ := KerRealEvenSixPolynomialAdapter1226.polynomial_adapter1226 d z
  have he : Real.exp (-U d (insertTime 0 z)) = (weight d z)⁻¹ := by
    simp only [weight, Real.exp_neg]
  rw [hP, hQ, he] at r0 r21
  have cd (j : ℕ) (i : Fin 3) : spatialCoordDeriv (co 2 j f) z i = D i (co 2 j f) z :=
    (D_eq _ (KerRealDefectCalculus1227.co_smooth hf 2 j) z hz i).symm
  simp only [cd, da, db, dc, dd] at r0 r21
  rw [D_comm _ (hp 0) 0 1 z hz] at r0
  rw [D_comm _ (hp 1) 1 0 z hz] at r21
  obtain ⟨h4, h5⟩ := (hrec z hz).2.2.2.2
  rw [h4, h5] at r0 r21
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hi : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by field_simp
  rw [hi] at r0 r21
  fin_cases k
  · change D 0 (D 0 (fun q => phi f q 0)) z + D 1 (D 1 (fun q => phi f q 0)) z +
      D 2 (D 2 (fun q => phi f q 0)) z =
      2 * ((weight d z)⁻¹)^2 * ((polyP d z)^2 + (polyQ z)^2) * phi f z 0
    linear_combination (norm := skip) -r21
    ring_nf
    all_goals try simp only [hs2]
    all_goals ring
  · change D 0 (D 0 (fun q => phi f q 1)) z + D 1 (D 1 (fun q => phi f q 1)) z +
      D 2 (D 2 (fun q => phi f q 1)) z =
      2 * ((weight d z)⁻¹)^2 * ((polyP d z)^2 + (polyQ z)^2) * phi f z 1
    linear_combination (norm := skip) r0
    ring_nf
    all_goals try simp only [hs2]
    all_goals ring


end KerRealEvenSixPrimitiveLaplacian209
