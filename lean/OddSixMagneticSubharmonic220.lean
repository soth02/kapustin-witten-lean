import MagneticSource214
import KerRealSubharmonicReconstruction1153
import KerRealOddFourCurrent902
import KerRealDefectVerticalConstancy1014
import OddSixSourceBound220
import OddSixMagneticRecon220
import KerRealOddSixMagneticRows220

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealOddSixMagneticSubharmonic220
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWE3HExt146 KWTargetApproximation KerRealSubharmonicCalculus1153
open scoped ContDiff Topology

theorem odd6_magnetic_subharmonic220 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 4 f)) z = 0)
    (m : SpatialPoint → PairValue) (hm : PairSmooth m)
    (hbm : ∀ z ∈ spatialH, oddB f z = Real.sqrt 2 • conjugateProduct d (m z) z)
    (hmu : ∀ z ∈ spatialH, MuRelations (weight d) (oddC f) (oddK f) m z) :
    ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) (fun z => ‖weight d z • m z‖ ^ 2) spatialH ∧
    (∀ z ∈ spatialH, 0 ≤ ‖weight d z • m z‖ ^ 2) ∧
    (∀ z ∈ spatialH, 0 ≤ KWCoordinateLaplacian.laplacian
      (fun p => ‖weight d ![p.1, p.2.1, p.2.2] • m ![p.1, p.2.1, p.2.2]‖ ^ 2) (z 0, z 1, z 2)) := by
  have hw := KerRealDefectVerticalConstancy1014.weight_contDiffOn1014 d hs
  refine ⟨((hw.smul hm).norm_sq ℝ).of_le (by decide), ?_, ?_⟩
  · intro z _
    exact sq_nonneg _
  intro z hz
  have hr := KerRealOddSixMagneticRecon220.odd6_magnetic_recon220 d hs f m hm hmu
  have hrows := KerRealOddSixMagneticRows220.odd6_magnetic_rows220 d f hf m z hz
    (hker z hz) (hbm z hz)
  have hcomm : ∀ p ∈ spatialH, D 0 (fun q => -g d 1 q) p =
      D 1 (fun q => -g d 0 q) p := by
    intro p hp
    rw [D_neg, D_neg,
      D_congr _ _ (fun x hx => g_eq_D d hs 1 x hx) 0 p hp,
      D_congr _ _ (fun x hx => g_eq_D d hs 0 x hx) 1 p hp,
      D_comm (u d) (u_smooth d hs) 0 1 p hp]
  have hn := KerRealMagneticSourceSubharmonic214.magnetic_source_subharmonic214
    (fun q => weight d q * m q 0) (fun q => weight d q * m q 1)
    (fun q => -g d 0 q) (fun q => -g d 1 q) (fun q => -g d 2 q)
    (co 4 3 f) (co 4 2 f) (co 4 4 f) (fun q => -co 4 5 f q)
    (fun q => 2 * ((weight d q)⁻¹)^2 * ((polyP d q)^2 + (polyQ q)^2))
    (hw.mul ((contDiffOn_piLp 2).mp hm 0))
    (hw.mul ((contDiffOn_piLp 2).mp hm 1))
    (g_smooth d hs 0).neg (g_smooth d hs 1).neg (g_smooth d hs 2).neg
    hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 hcomm z hz hrows.1 hrows.2
    (KerRealOddSixSourceBound220.odd6_source_bound220 d hs z hz)
  have heq : (fun p : KWCoordinateLaplacian.Point =>
      ‖weight d ![p.1,p.2.1,p.2.2] • m ![p.1,p.2.1,p.2.2]‖^2) =
      (fun p => (weight d ![p.1,p.2.1,p.2.2] * m ![p.1,p.2.1,p.2.2] 0)^2 +
        (weight d ![p.1,p.2.1,p.2.2] * m ![p.1,p.2.1,p.2.2] 1)^2) := by
    funext p
    exact KerRealOddFourCurrent902.pair_value_norm_sq _
  rw [heq]
  exact hn

end KerRealOddSixMagneticSubharmonic220
