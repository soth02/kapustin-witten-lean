import ScalarCollarValue
import A3ScalarHeightBalls
import A3ScalarRescaledJets

/-! Uniform actual scalar rescaling in the thin ordinary collar, obtained
from value comparison alone. No ThinScalarJets or derivative bound is used. -/
set_option autoImplicit false
noncomputable section
namespace KWScalarCollarNormalization
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryBound KWTargetScalarResidualInput KWActualRemainderJets
open KWA3ScalarRescaleDefs KWA3ScalarRescaledJets KWA3ScalarHeightBalls
open KWA3ScalarRemainderEquation Set
open KWA3ScalarForcingHolder (scalarBall)

theorem ordinary_of_root_distance (d : Data) (q : BoundaryPoint)
    (hq : 0 < rootDistance d q) : q ∈ ordinaryBoundary d := by
  change 0 < boundaryModulus d q
  rw [modulus_product]
  exact mul_pos (hq.trans_le (min_le_left _ _)) (hq.trans_le (min_le_right _ _))

theorem height_cube_root_distance (d : Data) (p : Point) (hy : 0 < p 3)
    (hthin : p 3 < rootDistance d (boundaryPoint p)/4)
    (z : Spatial) (hz : z ∈ scalarBall) :
    3*rootDistance d (boundaryPoint p)/4 ≤
      rootDistance d (boundaryPoint (transversePoint p (p 3) z)) := by
  have hd : 0 < rootDistance d (boundaryPoint p) := by linarith
  apply disk_root_distance d (boundaryPoint p) _ hd
  have hn : ‖z‖ < (1/4:ℝ) := by simpa [scalarBall] using hz
  have hz0 : |z 0| < (1/4:ℝ) := (norm_le_pi_norm z 0).trans_lt hn
  have hz1 : |z 1| < (1/4:ℝ) := (norm_le_pi_norm z 1).trans_lt hn
  have hs0 : (z 0)^2 < (1/4:ℝ)^2 := by nlinarith [abs_lt.mp hz0]
  have hs1 : (z 1)^2 < (1/4:ℝ)^2 := by nlinarith [abs_lt.mp hz1]
  have hs : (z 0)^2+(z 1)^2 ≤ (1/8:ℝ) := by linarith
  have hm := mul_le_mul_of_nonneg_left hs (sq_nonneg (p 3))
  have hyp : (p 3)^2 < (rootDistance d (boundaryPoint p)/4)^2 := by nlinarith
  change (p 1+p 3*z 0-p 1)^2+(p 2+p 3*z 1-p 2)^2 < _
  nlinarith

theorem height_cube_ratio (d : Data) (p : Point) (hy : 0 < p 3)
    (hthin : p 3 < rootDistance d (boundaryPoint p)/4)
    (z : Spatial) (hz : z ∈ scalarBall) :
    transversePoint p (p 3) z ∈ ordinaryRegion d ∧
      (transversePoint p (p 3) z) 3 /
        rootDistance d (boundaryPoint (transversePoint p (p 3) z)) ≤
          2*(p 3/rootDistance d (boundaryPoint p)) := by
  have hd : 0 < rootDistance d (boundaryPoint p) := by linarith
  have hdist := height_cube_root_distance d p hy hthin z hz
  have hdp : 0 < rootDistance d (boundaryPoint (transversePoint p (p 3) z)) := by linarith
  obtain ⟨hyp,_hlo,hhi⟩ := transverse_height_bounds p hy z hz
  refine ⟨⟨hyp,ordinary_of_root_distance d _ hdp⟩,?_⟩
  apply (div_le_iff₀ hdp).mpr
  apply (mul_le_mul_right hd).mp
  have hden : (2*(p 3/rootDistance d (boundaryPoint p))*
      rootDistance d (boundaryPoint (transversePoint p (p 3) z)))*
        rootDistance d (boundaryPoint p) =
      2*(p 3)*rootDistance d (boundaryPoint (transversePoint p (p 3) z)) := by
    field_simp
  rw [hden]
  have hm := mul_le_mul_of_nonneg_right hhi hd.le
  have hm2 := mul_le_mul_of_nonneg_left hdist hy.le
  nlinarith

theorem uniform_rescaled_value_data (d : Data) (hs : ScalarData d)
    (beta : ℝ) (hb1 : 1 < beta) (hb2 : beta < 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ p : Point, 0 < p 3 → p 3 < c*rootDistance d (boundaryPoint p) →
        (∀ z ∈ scalarBall, transversePoint p (p 3) z ∈ ordinaryRegion d) ∧
        (∀ z ∈ scalarBall, |rescaledRemainder d p z| ≤
          A*(p 3/rootDistance d (boundaryPoint p))^beta) ∧
        0 ≤ (p 3/rootDistance d (boundaryPoint p))^beta ∧
        (p 3/rootDistance d (boundaryPoint p))^beta ≤ 1 := by
  obtain ⟨cv,hcv,_hcv4,C,hC,hval⟩ := KWScalarCollarValue.thin_value_clause d hs beta hb1 hb2
  let c : ℝ := min (1/4) (cv/4)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc4 : c ≤ 1/4 := min_le_left _ _
  have hcv4 : c ≤ cv/4 := min_le_right _ _
  refine ⟨c,hc,hc4,C*2^beta,by positivity,?_⟩
  intro p hy hthin
  have hd : 0 < rootDistance d (boundaryPoint p) := by nlinarith
  have hthin4 : p 3 < rootDistance d (boundaryPoint p)/4 := by
    have hm := mul_le_mul_of_nonneg_right hc4 hd.le
    nlinarith
  have hr : p 3/rootDistance d (boundaryPoint p) < c := (div_lt_iff₀ hd).mpr hthin
  have hratio (z : Spatial) (hz : z ∈ scalarBall) := height_cube_ratio d p hy hthin4 z hz
  refine ⟨fun z hz => (hratio z hz).1,?_,Real.rpow_nonneg (div_pos hy hd).le _,
    Real.rpow_le_one (div_pos hy hd).le (by linarith) (by linarith)⟩
  intro z hz
  have hreg := (hratio z hz).1
  have hdp := KWA3ScalarCompactJets.root_distance_positive d _ hreg.2
  have hpv : (transversePoint p (p 3) z) 3 <
      cv*rootDistance d (boundaryPoint (transversePoint p (p 3) z)) := by
    apply (div_lt_iff₀ hdp).mp
    exact (hratio z hz).2.trans_lt (by nlinarith)
  have hv := hval (boundaryPoint (transversePoint p (p 3) z))
    ((transversePoint p (p 3) z) 3) hreg.1 hpv
  change |scalarRemainder d (transversePoint p (p 3) z)| ≤ _
  rw [scalar_remainder_eq d _ hreg.1 hreg.2]
  refine hv.trans ?_
  have hp := Real.rpow_le_rpow (div_pos hreg.1 hdp).le (hratio z hz).2 (by linarith : 0 ≤ beta)
  have hm := mul_le_mul_of_nonneg_left hp hC
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (div_pos hy hd).le] at hm
  simpa only [mul_assoc] using hm

end KWScalarCollarNormalization
