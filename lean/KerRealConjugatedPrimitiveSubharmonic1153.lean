import KerRealSubharmonicReconstruction1153
import KerRealSubharmonicCore1153

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealConjugatedPrimitiveSubharmonic1140
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation KWMinimumTarget
open KerRealLiteralReconstruction1106 KerRealOddFourRawSystem907 KerRealOddFourCurrent902
open KerRealMagneticSubharmonicJetAlgebra1151 KerRealSubharmonicCalculus1153
open MeasureTheory
open scoped ContDiff ENNReal

theorem conjugated_primitive_norm_sq_subharmonic1140
    (hb : BottomTrace) (hp : PrimitiveFubini) (hz : ZeroVerticalConstant)
    (d : Data) (hd : ValidData d) (hs : ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) :
    let h : SpatialPoint → ℝ := fun z => ‖(weight d z)⁻¹ • psi d f z‖^2
    ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) h spatialH ∧
    (∀ z ∈ spatialH, 0 ≤ h z) ∧
    (∀ z ∈ spatialH,
      0 ≤ KWCoordinateLaplacian.laplacian (fun p => h ![p.1, p.2.1, p.2.2]) (z 0, z 1, z 2)) := by
  dsimp only
  have hr := reconstruction_q1153 hb hp hz d hd hs f hf hE hker
  have hbase := norm_sq_C2_nonneg1153 d hs f hr.1
  refine ⟨hbase.1, hbase.2, ?_⟩
  intro z hmem
  have hq (k : Fin 2) := q_smooth d hs f hr.1 k
  have hg (i : Fin 3) := g_smooth d hs i
  have hco (k : ℕ) := co_smooth 3 k f hf
  let V : SpatialPoint → ℝ := fun p =>
    KWPolynomialKWReconstruction.potential (roots d) (p 0,p 1,p 2) * Real.exp (-2*u d p)
  have hcomm : ∀ p ∈ spatialH, D 0 (g d 1) p = D 1 (g d 0) p := by
    intro p hp'
    rw [D_congr _ _ (fun x hx => g_eq_D d hs 1 x hx) 0 p hp',
      D_congr _ _ (fun x hx => g_eq_D d hs 0 x hx) 1 p hp']
    exact D_comm (u d) (u_smooth d hs) 0 1 p hp'
  have hR0 : ∀ p ∈ spatialH,
      D 0 (co 3 0 f) p + D 1 (co 3 1 f) p + D 2 (co 3 2 f) p -
        g d 0 p * co 3 0 f p - g d 1 p * co 3 1 f p - g d 2 p * co 3 2 f p = 0 := by
    intro p hp'
    rw [D_eq _ (hco 0) p hp' 0, D_eq _ (hco 1) p hp' 1, D_eq _ (hco 2) p hp' 2]
    exact (hpt_eq_zero_iff_residuals d f p).mp (hker p hp') 0
  have hR1 : ∀ p ∈ spatialH,
      D 1 (co 3 0 f) p - D 0 (co 3 1 f) p - D 2 (co 3 3 f) p -
        g d 1 p * co 3 0 f p + g d 0 p * co 3 1 f p + g d 2 p * co 3 3 f p = 0 := by
    intro p hp'
    rw [D_eq _ (hco 0) p hp' 1, D_eq _ (hco 1) p hp' 0, D_eq _ (hco 3) p hp' 2]
    exact (hpt_eq_zero_iff_residuals d f p).mp (hker p hp') 1
  have hV : ∀ p ∈ spatialH, (D 0 (g d 0) p + D 1 (g d 1) p + D 2 (g d 2) p) + V p = 0 := by
    intro p hp'
    rw [D_congr _ _ (fun x hx => g_eq_D d hs 0 x hx) 0 p hp',
      D_congr _ _ (fun x hx => g_eq_D d hs 1 x hx) 1 p hp',
      D_congr _ _ (fun x hx => g_eq_D d hs 2 x hx) 2 p hp',
      ← laplacian_D1153 (u d) (u_smooth d hs) p hp']
    exact hs.2.1 (p 0,p 1,p 2) hp'
  have hVp : ∀ p ∈ spatialH, 0 ≤ V p := by
    intro p _
    apply mul_nonneg
    · unfold KWPolynomialKWReconstruction.potential KWPhysicalJetGeometry.planarPotential
      apply Finset.prod_nonneg
      intro i _
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact (Real.exp_pos _).le
  have hn := differential_application1153
    (q d f 0) (q d f 1) (g d 0) (g d 1) (g d 2)
    (co 3 0 f) (co 3 1 f) (co 3 2 f) (co 3 3 f) V
    (hq 0) (hq 1) (hg 0) (hg 1) (hg 2)
    (fun p hp' => (hr.2 p hp').1)
    (fun p hp' => (hr.2 p hp').2.1)
    (fun p hp' => (hr.2 p hp').2.2.1)
    (fun p hp' => (hr.2 p hp').2.2.2)
    hcomm hR0 hR1 hV hVp z hmem
  have heq : (fun p : KWCoordinateLaplacian.Point => ‖(weight d ![p.1,p.2.1,p.2.2])⁻¹ •
      psi d f ![p.1,p.2.1,p.2.2]‖^2) =
      (fun p => (q d f 0 ![p.1,p.2.1,p.2.2])^2 + (q d f 1 ![p.1,p.2.1,p.2.2])^2) := by
    funext p
    exact pair_value_norm_sq _
  rw [heq]
  exact hn

end KerRealConjugatedPrimitiveSubharmonic1140
