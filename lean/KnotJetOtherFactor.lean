import KnotNormalizationCoefficient

/-! The nonvanishing polynomial factor is restored in the literal signed
knot model. All estimates here are elementary smooth finite geometry. -/
set_option autoImplicit false
noncomputable section
namespace KWKnotJetOtherFactor
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWKnotNormalization KWA3ScalarRescaleDefs KWScalarAffineJets
open KWScalarSchauderGradient (canonicalGradient)
open Set Metric Filter
open scoped ContDiff Topology

def rootVector (d : Data) (j : Fin 2) : Spatial := ![center d j,0,0]
def otherSquare (d : Data) (j : Fin 2) (z : Spatial) : ℝ :=
  (z 0-center d (Fin.rev j))^2+(z 1)^2
def otherLog (d : Data) (j : Fin 2) (z : Spatial) : ℝ :=
  Real.log (Real.sqrt (otherSquare d j z))
def otherRegion (d : Data) (j : Fin 2) : Set Spatial := {z | 0<otherSquare d j z}

theorem opposite_center (d : Data) (j : Fin 2) : center d (Fin.rev j)= -center d j := by
  fin_cases j <;> norm_num [KWTargetApproximation.center,Fin.rev]

theorem center_nonzero (d : Data) (j : Fin 2) (ha : 0<d.a) : center d j≠0 := by
  fin_cases j <;> simpa [KWTargetApproximation.center] using ha.ne'

theorem other_region_open (d : Data) (j : Fin 2) : IsOpen (otherRegion d j) :=
  isOpen_lt continuous_const (((continuous_apply 0).sub continuous_const).pow 2 |>.add
    ((continuous_apply 1).pow 2))

theorem other_smooth (d : Data) (j : Fin 2) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (otherLog d j) (otherRegion d j) := by
  intro z hz
  have hpoly : ContDiffAt ℝ (∞ : WithTop ℕ∞) (otherSquare d j) z :=
    (((contDiff_apply ℝ ℝ (0 : Fin 3)).sub contDiff_const).pow 2 |>.add
      ((contDiff_apply ℝ ℝ (1 : Fin 3)).pow 2)).contDiffAt
  exact ((hpoly.sqrt (ne_of_gt hz)).log (ne_of_gt (Real.sqrt_pos.mpr hz))).contDiffWithinAt

theorem other_at_root (d : Data) (j : Fin 2) :
    otherLog d j (rootVector d j)=Real.log |2*center d j| := by
  unfold otherLog otherSquare rootVector
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,zero_pow (by norm_num : 2≠0),add_zero,
    opposite_center,sub_neg_eq_add]
  rw [show center d j+center d j=2*center d j by ring,Real.sqrt_sq_eq_abs]

theorem root_in_region (d : Data) (j : Fin 2) (ha : 0<d.a) :
    rootVector d j∈otherRegion d j := by
  change 0<(center d j-center d (Fin.rev j))^2+(0:ℝ)^2
  rw [opposite_center]
  have hc := center_nonzero d j ha
  have ht : center d j- -center d j≠0 := by intro h; apply hc; linarith
  positivity

theorem vector_distance_le_radius (d : Data) (j : Fin 2) (p : Point) :
    dist (vectorPoint p) (rootVector d j)≤distance d j p := by
  have hr : 0≤distance d j p := Real.sqrt_nonneg _
  have hs : (distance d j p)^2=(p 1-center d j)^2+(p 2)^2+(p 3)^2 :=
    Real.sq_sqrt (by positivity)
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  have h0 := sq_nonneg (p 1-center d j)
  have h1 := sq_nonneg (p 2)
  have h2 := sq_nonneg (p 3)
  fin_cases i <;> dsimp [vectorPoint,rootVector] <;>
    apply abs_le.mpr <;> constructor <;> nlinarith

theorem other_factor_bounds (d : Data) (j : Fin 2) (ha : 0<d.a) :
    ∃C : ℝ,0≤C ∧ ∃delta : ℝ,0<delta ∧
      ∀p : Point,distance d j p<delta → vectorPoint p∈otherRegion d j ∧
      |otherLog d j (vectorPoint p)-Real.log (|2*center d j|)|≤C*distance d j p ∧
      ‖canonicalGradient (otherLog d j) (vectorPoint p)‖≤C := by
  obtain ⟨delta,hdelta,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((other_region_open d j).mem_nhds (root_in_region d j ha))
  let K := closedBall (rootVector d j) delta
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨A,hA,hval,hlip⟩ := KWA3ActualBackgroundHolderGeometry.compact_smooth_lipschitz
    (otherRegion d j) K (otherLog d j) (other_region_open d j) hK hsub
    ((other_smooth d j).of_le (by simp))
  obtain ⟨B,hB,hgrad,_⟩ := KWA3ActualBackgroundHolderGeometry.compact_smooth_lipschitz
    (otherRegion d j) K (canonicalGradient (otherLog d j)) (other_region_open d j) hK hsub
    ((gradient_smoothOn (otherRegion d j) (other_region_open d j) (otherLog d j)
      (other_smooth d j)).of_le (by simp))
  refine ⟨A+B,add_nonneg hA hB,delta,hdelta,?_⟩
  intro p hp
  have hv : vectorPoint p∈K := (vector_distance_le_radius d j p).trans hp.le
  have hroot : rootVector d j∈K := mem_closedBall_self hdelta.le
  refine ⟨hsub hv,?_,(hgrad _ hv).trans (by linarith)⟩
  rw [←other_at_root d j]
  exact (hlip _ hv _ hroot).trans ((mul_le_mul_of_nonneg_left
    (vector_distance_le_radius d j p) hA).trans (by
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB)
        (show 0≤distance d j p from Real.sqrt_nonneg _)))

end KWKnotJetOtherFactor
