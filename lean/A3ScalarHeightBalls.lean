import A3ScalarCompactJets
import A3ScalarRescaleDefs
import A3ScalarForcingHolder

noncomputable section
namespace KWA3ScalarHeightBalls
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryBound KWTargetScalarResidualInput KWActualRemainderJets
open KWA3ScalarCompactJets KWA3ScalarRescaleDefs Set Metric
open KWA3ScalarForcingHolder (scalarBall)

theorem transverse_height_bounds (p : Point) (hp : 0 < p 3)
    (z : Spatial) (hz : z ∈ scalarBall) :
    0 < (transversePoint p (p 3) z) 3 ∧
    p 3 ≤ 2*(transversePoint p (p 3) z) 3 ∧
    (transversePoint p (p 3) z) 3 ≤ (5/4:ℝ)*p 3 := by
  have hn : ‖z‖ < (1/4:ℝ) := by simpa [scalarBall] using hz
  have hc : |z 2| < (1/4:ℝ) := (norm_le_pi_norm z 2).trans_lt hn
  have hc1 := mul_le_mul_of_nonneg_left (abs_lt.mp hc).1.le hp.le
  have hc2 := mul_le_mul_of_nonneg_left (abs_lt.mp hc).2.le hp.le
  change 0 < p 3+p 3*z 2 ∧ p 3 ≤ 2*(p 3+p 3*z 2) ∧
    p 3+p 3*z 2 ≤ (5/4:ℝ)*p 3
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem transverse_boundary_dist (p : Point) (hp : 0 ≤ p 3) (z : Spatial) :
    dist (boundaryPoint (transversePoint p (p 3) z)) (boundaryPoint p) ≤ p 3*‖z‖ := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hp (norm_nonneg z))).mpr
  intro i
  fin_cases i
  · simpa [boundaryPoint,transversePoint] using mul_nonneg hp (norm_nonneg z)
  · simpa [boundaryPoint,transversePoint,abs_mul,abs_of_nonneg hp] using
      mul_le_mul_of_nonneg_left (norm_le_pi_norm z 0) hp
  · simpa [boundaryPoint,transversePoint,abs_mul,abs_of_nonneg hp] using
      mul_le_mul_of_nonneg_left (norm_le_pi_norm z 1) hp

/-- The actual rescaled scalar on every height cube over any compact ordinary
window has value and first-jet bounds with one height-independent constant.
The buffer and the smaller height cap are constructed, not assumed. -/
theorem compact_rescaled_scalar_data (d : Data) (beta : ℝ) (hb : 0 ≤ beta)
    (hj : ThinScalarJets d beta) (K : Set BoundaryPoint)
    (hK : IsCompact K) (ho : K ⊆ ordinaryBoundary d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 ∧
      ∀ p : Point, boundaryPoint p ∈ K → 0 < p 3 → p 3 < eta →
      ∀ z ∈ scalarBall,
        (transversePoint p (p 3) z) ∈ halfSpace ∧
        boundaryPoint (transversePoint p (p 3) z) ∈ ordinaryBoundary d ∧
        |rescaledRemainder d p z| ≤ A*(p 3)^beta ∧
        (∀ i : Fin 3, p 3*|gradientError d (transversePoint p (p 3) z) i|
          ≤ A*(p 3)^beta) := by
  obtain ⟨r,hr,hKr,hro⟩ := compact_ordinary_buffer d K hK ho
  obtain ⟨C,hC,t,ht,hjets⟩ := compact_scalar_jets d beta hb hj
    (cthickening r K) hKr hro
  let A := 2*C*(5/4:ℝ)^beta
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A,hA,min 1 (min r (t/2)),lt_min zero_lt_one (lt_min hr (by positivity)),
    min_le_left _ _,?_⟩
  intro p hp hy hsmall z hz
  have hn : ‖z‖ < (1/4:ℝ) := by simpa [scalarBall] using hz
  have hy1 : p 3 ≤ 1 := (hsmall.trans_le (min_le_left _ _)).le
  have hyr : p 3 < r := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hyt : p 3 < t/2 := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hpos,hscale,hupper⟩ := transverse_height_bounds p hy z hz
  have hbuffer : boundaryPoint (transversePoint p (p 3) z) ∈ cthickening r K := by
    apply mem_cthickening_of_dist_le _ (boundaryPoint p) r K hp
    exact (transverse_boundary_dist p hy.le z).trans (by nlinarith)
  have hcap : (transversePoint p (p 3) z) 3 < t := by linarith
  obtain ⟨hv,hg,_hh⟩ := hjets _ hbuffer hpos hcap
  have hpow : ((transversePoint p (p 3) z) 3)^beta ≤
      (5/4:ℝ)^beta*(p 3)^beta := by
    simpa only [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5/4) hy.le] using
      Real.rpow_le_rpow hpos.le hupper hb
  refine ⟨hpos,hro hbuffer,?_,?_⟩
  · exact hv.trans ((mul_le_mul_of_nonneg_left hpow hC).trans (by
      dsimp [A]
      nlinarith [mul_nonneg hC (mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 5/4) beta)
        (Real.rpow_nonneg hy.le beta))]))
  · intro i
    calc
      _ ≤ 2*((transversePoint p (p 3) z) 3*|gradientError d (transversePoint p (p 3) z) i|) := by
        nlinarith [mul_le_mul_of_nonneg_right hscale
          (abs_nonneg (gradientError d (transversePoint p (p 3) z) i))]
      _ ≤ 2*(C*((transversePoint p (p 3) z) 3)^beta) :=
        mul_le_mul_of_nonneg_left (hg i) (by norm_num)
      _ ≤ 2*(C*((5/4:ℝ)^beta*(p 3)^beta)) := by gcongr
      _ = _ := by dsimp [A]; ring

end KWA3ScalarHeightBalls
