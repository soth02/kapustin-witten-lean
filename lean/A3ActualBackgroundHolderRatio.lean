import A3ActualBackgroundHolderGeometry
import A3ScalarCompactJets
import A3RotationPhysical
noncomputable section
namespace KWA3ActualBackgroundHolderRatio
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary
open KWTargetOrdinaryBound KWA3RotationPhysical KWA3RotationSmooth
open Set
open scoped ContDiff

def planarSquare (d : Data) (i : Fin 2) (p : Point) : ℝ :=
  (p 1-center d i)^2+(p 2)^2
def ordinaryCylinder (d : Data) : Set Point :=
  {p | boundaryPoint p∈ordinaryBoundary d}
def ratioCoefficient (d : Data) (p : Point) : ℝ :=
  -(planarSquare d 0 p+planarSquare d 1 p+(p 3)^2)/
    (distanceProduct d p*(boundaryModulus d (boundaryPoint p)+distanceProduct d p))

theorem planar_positive (d : Data) (p : Point) (hp : p∈ordinaryCylinder d) (i : Fin 2) :
    0<planarSquare d i p := by
  have hr := KWA3ScalarCompactJets.root_distance_positive d (boundaryPoint p) hp
  have hi : 0<planarDistance d i (boundaryPoint p) := by
    fin_cases i
    · exact hr.trans_le (min_le_left _ _)
    · exact hr.trans_le (min_le_right _ _)
  exact Real.sqrt_pos.mp hi

theorem product_positive (d : Data) (p : Point) (hp : p∈ordinaryCylinder d) :
    0<distanceProduct d p := by
  apply mul_pos <;> apply Real.sqrt_pos.mpr
  · exact add_pos_of_pos_of_nonneg (planar_positive d p hp 0) (sq_nonneg _)
  · exact add_pos_of_pos_of_nonneg (planar_positive d p hp 1) (sq_nonneg _)

theorem ratio_factorization (d : Data) (p : Point) (hp : p∈ordinaryCylinder d) :
    boundaryModulus d (boundaryPoint p)/distanceProduct d p-1=
      (p 3)^2*ratioCoefficient d p := by
  have hD := product_positive d p hp
  have hm : 0<boundaryModulus d (boundaryPoint p) := hp
  have hds (i : Fin 2) : (distance d i p)^2=planarSquare d i p+(p 3)^2 :=
    Real.sq_sqrt (by positivity)
  have hps (i : Fin 2) : (planarDistance d i (boundaryPoint p))^2=planarSquare d i p :=
    Real.sq_sqrt (by positivity)
  have he : (distanceProduct d p)^2=(boundaryModulus d (boundaryPoint p))^2+
      (p 3)^2*(planarSquare d 0 p+planarSquare d 1 p+(p 3)^2) := by
    rw [distanceProduct,modulus_product,mul_pow,mul_pow,hds,hds,hps,hps]
    ring
  unfold ratioCoefficient
  field_simp [ne_of_gt hD,ne_of_gt (add_pos hm hD)]
  nlinarith

theorem ordinaryCylinder_open (d : Data) : IsOpen (ordinaryCylinder d) :=
  (ordinary_open d).preimage boundaryPoint_smooth.continuous

theorem ratio_coefficient_smooth (d : Data) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (ratioCoefficient d) (ordinaryCylinder d) := by
  have hsq (i : Fin 2) : ContDiff ℝ (∞ : WithTop ℕ∞) (planarSquare d i) :=
    (((contDiff_apply ℝ ℝ 1).sub contDiff_const).pow 2).add ((contDiff_apply ℝ ℝ 2).pow 2)
  have hdist (i : Fin 2) : ContDiffOn ℝ (∞ : WithTop ℕ∞) (distance d i) (ordinaryCylinder d) :=
    ((hsq i).add ((contDiff_apply ℝ ℝ 3).pow 2)).contDiffOn.sqrt (fun p hp=>
      ne_of_gt (add_pos_of_pos_of_nonneg (planar_positive d p hp i) (sq_nonneg _)))
  have hD : ContDiffOn ℝ (∞ : WithTop ℕ∞) (distanceProduct d) (ordinaryCylinder d) :=
    (hdist 0).mul (hdist 1)
  have hm : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun p=>boundaryModulus d (boundaryPoint p)) (ordinaryCylinder d) := by
    have hplan (i : Fin 2) : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun p=>planarDistance d i (boundaryPoint p)) (ordinaryCylinder d) :=
      (hsq i).contDiffOn.sqrt (fun p hp=>ne_of_gt (planar_positive d p hp i))
    simpa only [modulus_product] using (hplan 0).mul (hplan 1)
  exact ((((hsq 0).add (hsq 1)).add ((contDiff_apply ℝ ℝ 3).pow 2)).neg.contDiffOn).div
    (hD.mul (hm.add hD)) (fun p hp=>ne_of_gt (mul_pos (product_positive d p hp)
      (add_pos hp (product_positive d p hp))))

end KWA3ActualBackgroundHolderRatio
