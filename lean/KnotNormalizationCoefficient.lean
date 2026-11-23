import KnotNormalizationJets
import A3ActualBackgroundHolderGeometry

/-! Uniform smooth coefficient control uses compact normalized directions,
including the equatorial limit. No positive angular-height lower bound is
required: the displaced unit vector stays uniformly away from zero. -/
set_option autoImplicit false
noncomputable section
namespace KWKnotNormalization
open KWTargetPerturbation KWTargetApproximation KWA3ScalarRescaleDefs
open KWA3ScalarForcingHolder (scalarBall coefficient)
open Set Metric
open scoped ContDiff

def unitParameters : Set Spatial := {a | (a 0)^2+(a 1)^2+(a 2)^2=1}
def denominator (t : Spatial×Spatial) : ℝ :=
  (t.1 0+t.1 2*t.2 0)^2+(t.1 1+t.1 2*t.2 1)^2+(t.1 2+t.1 2*t.2 2)^2
def radialCoefficient (t : Spatial×Spatial) : ℝ := (t.1 2)^2/denominator t

theorem unit_parameter_bound (a : Spatial) (ha : a∈unitParameters) (i : Fin 3) : |a i|≤1 := by
  have hs := ha
  change (a 0)^2+(a 1)^2+(a 2)^2=1 at hs
  have h0 := sq_nonneg (a 0)
  have h1 := sq_nonneg (a 1)
  have h2 := sq_nonneg (a 2)
  fin_cases i <;> dsimp <;> apply abs_le.mpr <;> constructor <;> nlinarith

theorem unit_parameters_compact : IsCompact unitParameters := by
  apply (isCompact_closedBall (0:Spatial) 1).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro a ha
    simp only [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr (unit_parameter_bound a ha)

theorem denominator_lower (a : Spatial) (ha : a∈unitParameters)
    (z : Spatial) (hz : z∈closedBall 0 (1/4)) : (1/4:ℝ)≤denominator (a,z) := by
  have hn : ‖z‖≤(1/4:ℝ) := by simpa using hz
  have hc (i : Fin 3) : (z i)^2≤(1/16:ℝ) := by
    have hb := abs_le.mp ((norm_le_pi_norm z i).trans hn)
    nlinarith [sq_nonneg (z i)]
  have hdisp : (a 2*z 0)^2+(a 2*z 1)^2+(a 2*z 2)^2≤(3/16:ℝ)*(a 2)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (hc 0) (sq_nonneg (a 2)),
      mul_le_mul_of_nonneg_left (hc 1) (sq_nonneg (a 2)),
      mul_le_mul_of_nonneg_left (hc 2) (sq_nonneg (a 2))]
  have hh := (KWScalarNormalizedGeometry.translated_square_bounds (a 0) (a 1) (a 2)
    (a 2*z 0) (a 2*z 1) (a 2*z 2) hdisp).1
  change (a 0)^2+(a 1)^2+(a 2)^2=1 at ha
  rw [ha] at hh
  simpa only [mul_one] using hh

theorem radial_coefficient_uniform : ∃Q : ℝ, 0≤Q ∧
    (∀a∈unitParameters,∀z∈scalarBall, |radialCoefficient (a,z)|≤Q) ∧
    (∀a∈unitParameters,∀z∈scalarBall,∀w∈scalarBall,
      |radialCoefficient (a,z)-radialCoefficient (a,w)|≤Q*dist z w) := by
  let K : Set (Spatial×Spatial) := unitParameters ×ˢ closedBall 0 (1/4)
  let V : Set (Spatial×Spatial) := {t | 0<denominator t}
  have hd : ContDiff ℝ 1 denominator := by
    have ha (i : Fin 3) : ContDiff ℝ 1 (fun t : Spatial×Spatial=>t.1 i) :=
      (contDiff_apply ℝ ℝ i).comp contDiff_fst
    have hz (i : Fin 3) : ContDiff ℝ 1 (fun t : Spatial×Spatial=>t.2 i) :=
      (contDiff_apply ℝ ℝ i).comp contDiff_snd
    exact (((ha 0).add ((ha 2).mul (hz 0))).pow 2 |>.add
      (((ha 1).add ((ha 2).mul (hz 1))).pow 2)).add
      (((ha 2).add ((ha 2).mul (hz 2))).pow 2)
  have hVK : K⊆V := by intro t ht; exact lt_of_lt_of_le (by norm_num) (denominator_lower t.1 ht.1 t.2 ht.2)
  have hreg : ContDiffOn ℝ 1 radialCoefficient V :=
    ((((contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_fst).pow 2).contDiffOn).div
      hd.contDiffOn (fun t ht=>ne_of_gt ht)
  obtain ⟨Q,hQ,hval,hlip⟩ := KWA3ActualBackgroundHolderGeometry.compact_smooth_lipschitz
    V K radialCoefficient (isOpen_lt continuous_const hd.continuous)
    (unit_parameters_compact.prod (isCompact_closedBall _ _)) hVK hreg
  refine ⟨Q,hQ,?_,?_⟩
  · intro a ha z hz
    exact hval (a,z) ⟨ha,ball_subset_closedBall hz⟩
  · intro a ha z hz w hw
    simpa using hlip (a,z) ⟨ha,ball_subset_closedBall hz⟩ (a,w) ⟨ha,ball_subset_closedBall hw⟩

def knotParameter (d : Data) (j : Fin 2) (p : Point) : Spatial :=
  ![(p 1-center d j)/distance d j p,p 2/distance d j p,p 3/distance d j p]

theorem knot_parameter_unit (d : Data) (j : Fin 2) (p : Point) (hy : 0<p 3) :
    knotParameter d j p∈unitParameters := by
  have hr : 0<distance d j p := Real.sqrt_pos.mpr (by
    nlinarith [sq_nonneg (p 1-center d j),sq_nonneg (p 2),sq_pos_of_pos hy])
  have hs : (distance d j p)^2=(p 1-center d j)^2+(p 2)^2+(p 3)^2 :=
    Real.sq_sqrt (by positivity)
  change ((p 1-center d j)/distance d j p)^2+(p 2/distance d j p)^2+
    (p 3/distance d j p)^2=1
  field_simp [hr.ne']
  nlinarith [hs]

theorem radial_coefficient_actual (d : Data) (j : Fin 2) (p : Point)
    (hy : 0<p 3) (z : Spatial) :
    radialCoefficient (knotParameter d j p,z)= (p 3)^2/
      KWKnotEquation.fullSquare (center d j) (tuplePoint (vectorPoint p+p 3 •z)) := by
  have hr : 0<distance d j p := Real.sqrt_pos.mpr (by
    nlinarith [sq_nonneg (p 1-center d j),sq_nonneg (p 2),sq_pos_of_pos hy])
  unfold radialCoefficient denominator knotParameter
  change (p 3/distance d j p)^2/
    (((p 1-center d j)/distance d j p+p 3/distance d j p*z 0)^2+
      (p 2/distance d j p+p 3/distance d j p*z 1)^2+
      (p 3/distance d j p+p 3/distance d j p*z 2)^2)=_
  have hd : ((p 1-center d j)/distance d j p+p 3/distance d j p*z 0)^2+
      (p 2/distance d j p+p 3/distance d j p*z 1)^2+
      (p 3/distance d j p+p 3/distance d j p*z 2)^2 =
      KWKnotEquation.fullSquare (center d j) (tuplePoint (vectorPoint p+p 3 •z))/(distance d j p)^2 := by
    simp [KWKnotEquation.fullSquare,tuplePoint,vectorPoint]
    field_simp
    ring
  rw [hd,div_pow,div_div_div_cancel_right₀ (pow_ne_zero 2 hr.ne')]

theorem normalized_coefficient_uniform : ∃Q : ℝ, 0≤Q ∧
    ∀d : Data,∀j : Fin 2,∀p : Point,0<p 3 →
    (∀z∈scalarBall, |coefficient z-radialCoefficient (knotParameter d j p,z)|≤Q) ∧
    (∀z∈scalarBall,∀w∈scalarBall,
      |(coefficient z-radialCoefficient (knotParameter d j p,z))-
       (coefficient w-radialCoefficient (knotParameter d j p,w))|≤Q*dist z w) := by
  obtain ⟨A,hA,ha,hal⟩ := KWA3ScalarForcingHolder.coefficient_uniform
  obtain ⟨B,hB,hb,hbl⟩ := radial_coefficient_uniform
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro d j p hp
  have hu := knot_parameter_unit d j p hp
  constructor
  · intro z hz
    exact (abs_sub _ _).trans (add_le_add (ha z hz) (hb _ hu z hz))
  · intro z hz w hw
    have he : (coefficient z-radialCoefficient (knotParameter d j p,z))-
      (coefficient w-radialCoefficient (knotParameter d j p,w))=
      (coefficient z-coefficient w)-
      (radialCoefficient (knotParameter d j p,z)-radialCoefficient (knotParameter d j p,w)) := by ring
    rw [he]
    exact (abs_sub _ _).trans (by nlinarith [hal z hz w hw,hbl _ hu z hz w hw])

end KWKnotNormalization
