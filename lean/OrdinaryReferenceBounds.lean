import OrdinaryTransitionRegion
import FermiRatioDerivativeBounds
import FermiThinCoreBounds

/-! Explicit ordinary-reference bounds for the literal two-root regularizer.
The compact reference region supplies rootDistance >= r1. Every derivative
is canonical; no scalar PDE, asymptotic rate, or desired bound is a premise.
The estimates hold for 0<y<=Y and are uniform as y decreases to zero; boundary
derivative values at y=0 are not asserted or needed by this consumer. -/
noncomputable section
namespace KWOrdinaryReferenceBounds
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary
open KWTargetOrdinaryBound KWTargetFermiResidualProfile
open KWTargetFermiRegularizerBounds KWTargetFermiRatioDerivativeBounds
open KWOrdinaryTransitionRegion
open KWStaticKWDerivatives (coordDeriv)

def regularizerDerivativeConstant (d : Data) : ℝ := 2/d.r1^2+2*d.Y/d.r1^3

private theorem time_derivative_zero (d : Data) (q : BoundaryPoint) (y : ℝ) :
    coordDeriv (modulusRatio d) (extendPoint q y) 0=0 := by
  change deriv (fun _ : ℝ => modulusRatio d (extendPoint q y)) (q 0)=0
  exact deriv_const _ _

/-- A numerical value bound and uniform first-derivative bound on the whole
positive-height ordinary collar. The Y/r1^3 part retains the tangential y²
estimate even when Y is larger than the thin-collar radius. -/
theorem regularizer_bounds (d : Data) (hd : ValidData d) :
    0≤regularizerDerivativeConstant d ∧ ∀q∈ordinaryRegion d, ∀y:ℝ,
      0<y → y≤d.Y →
      |modulusRatio d (extendPoint q y)-1|≤y^2/d.r1^2 ∧
      (∀axis:Fin 4, |coordDeriv (modulusRatio d) (extendPoint q y) axis|≤
        regularizerDerivativeConstant d*y) := by
  have hr : 0<d.r1 := hd.2.1
  have hY : 0<d.Y := hd.2.2.2.2.1
  refine ⟨by unfold regularizerDerivativeConstant; positivity,?_⟩
  intro q hq y hy hyY
  have hproj : boundaryPoint (extendPoint q y)=q := by ext i; fin_cases i <;> rfl
  have hp : extendPoint q y∈halfSpace := hy
  have ho : boundaryPoint (extendPoint q y)∈ordinaryBoundary d := by
    rw [hproj]
    exact ordinary_region_off_roots d hd hq
  have hdroot : d.r1≤rootDistance d q := root_distance_lower d hd q hq
  have hm : 0<rootDistance d q := hr.trans_le hdroot
  have hs2 : d.r1^2≤(rootDistance d q)^2 := pow_le_pow_left₀ hr.le hdroot 2
  have hs3 : d.r1^3≤(rootDistance d q)^3 := pow_le_pow_left₀ hr.le hdroot 3
  have hratio := (modulus_ratio_bounds d (extendPoint q y) hp ho).2
  have hdisc := (height_discrepancy_bounds d (extendPoint q y) hp ho).2
  rw [←regularizer_defect_identity d (extendPoint q y) hp] at hdisc
  change (1-modulusRatio d (extendPoint q y))/y≤y/(rootDistance d q)^2 at hdisc
  have hdefect := (div_le_iff₀ hy).mp hdisc
  have hnormal : |coordDeriv (modulusRatio d) (extendPoint q y) 3|≤2*y/d.r1^2 := by
    have h := ratio_normal_bound d (extendPoint q y) hp ho
    change _≤2*y/(rootDistance d q)^2 at h
    exact h.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hr _) hs2)
  have htangent (i : Fin 2) :
      |coordDeriv (modulusRatio d) (extendPoint q y) i.castSucc.succ|≤2*y^2/d.r1^3 := by
    have h := ratio_tangential_bound d (extendPoint q y) hp ho i
    change _≤2*y^2/(rootDistance d q)^3 at h
    exact h.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hr _) hs3)
  have hnormalC : 2*y/d.r1^2≤regularizerDerivativeConstant d*y := by
    have hn : 0≤2*d.Y/d.r1^3 := by positivity
    calc
      2*y/d.r1^2=(2/d.r1^2)*y := by ring
      _≤regularizerDerivativeConstant d*y :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hn) hy.le
  have htangentC : 2*y^2/d.r1^3≤regularizerDerivativeConstant d*y := by
    have hpow : y^2≤d.Y*y := by nlinarith
    have he := mul_le_mul_of_nonneg_left hpow (show 0≤2/d.r1^3 by positivity)
    have hn : 0≤2/d.r1^2 := by positivity
    calc
      2*y^2/d.r1^3=(2/d.r1^3)*y^2 := by ring
      _≤(2/d.r1^3)*(d.Y*y) := he
      _=(2*d.Y/d.r1^3)*y := by ring
      _≤regularizerDerivativeConstant d*y :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hn) hy.le
  constructor
  · calc
      |modulusRatio d (extendPoint q y)-1|=1-modulusRatio d (extendPoint q y) := by
        rw [abs_of_nonpos (by linarith)]
        ring
      _≤(y/(rootDistance d q)^2)*y := hdefect
      _=y^2/(rootDistance d q)^2 := by ring
      _≤y^2/d.r1^2 := div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hr _) hs2
  · intro axis
    fin_cases axis
    · change |coordDeriv (modulusRatio d) (extendPoint q y) 0|≤_
      rw [time_derivative_zero,abs_zero]
      exact mul_nonneg (by unfold regularizerDerivativeConstant; positivity) hy.le
    · exact (htangent 0).trans htangentC
    · exact (htangent 1).trans htangentC
    · exact hnormal.trans hnormalC

open KWTargetOrdinaryTrace KWTargetFermiProfileTangential
open KWTargetFermiThinCoreBounds
open KWStaticKWDerivatives (coordDeriv_eq hasCoordDeriv_neg)

private theorem reference_continuous (d : Data) :
    ContinuousOn (referenceTangential d) (ordinaryBoundary d) := by
  have hr (p : Point) : Pr d p=p 1^2-p 2^2-d.a^2 := by
    simp [Pr,roots,KWScalarCoordinateBridge.polyRe,
      KWComplexRootPotential.polynomial,KWComplexRootPotential.factor]
    ring
  have hi (p : Point) : KWTargetApproximation.Pi d p=2*p 1*p 2 := by
    simp [KWTargetApproximation.Pi,roots,KWScalarCoordinateBridge.polyIm,
      KWComplexRootPotential.polynomial,KWComplexRootPotential.factor]
    ring
  have hn : ∀q∈ordinaryBoundary d,
      (q 1^2-q 2^2-d.a^2)^2+(2*q 1*q 2)^2≠0 := by
    intro q hq
    change 0<Real.sqrt _ at hq
    rw [Real.sqrt_pos,hr,hi] at hq
    exact ne_of_gt hq
  apply continuousOn_pi.mpr
  intro i
  fin_cases i <;> apply ContinuousOn.div <;> first | fun_prop | exact hn

/-- The literal normalized polynomial phases and their canonical derivatives
are uniformly bounded on the fixed ordinary region. Their height independence
makes this bound valid at every height; no scalar or asymptotic input occurs. -/
theorem phase_bounds (d : Data) (hd : ValidData d) :
    ∃C:ℝ, 0≤C ∧ ∀q∈ordinaryRegion d, ∀y:ℝ, ∀axis:Fin 4, ∀k:Fin 3,
      |boundaryT1 d q k|≤1 ∧ |boundaryT2 d q k|≤1 ∧
      |coordDeriv (fun p=>boundaryT1 d (boundaryPoint p) k)
        (extendPoint q y) axis|≤C ∧
      |coordDeriv (fun p=>boundaryT2 d (boundaryPoint p) k)
        (extendPoint q y) axis|≤C := by
  obtain ⟨B,hB⟩ := (ordinary_compact d hd).exists_bound_of_continuousOn
    ((reference_continuous d).mono (ordinary_region_off_roots d hd))
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro q hq y axis k
  have ho := ordinary_region_off_roots d hd hq
  have hproj : boundaryPoint (extendPoint q y)=q := by ext i; fin_cases i <;> rfl
  have ho' : boundaryPoint (extendPoint q y)∈ordinaryBoundary d := by simpa [hproj] using ho
  have hrate : |phaseRate d (extendPoint q y) axis|≤max B 0 := by
    have hcomp (i : Fin 2) : |referenceTangential d q i|≤max B 0 :=
      (norm_le_pi_norm (referenceTangential d q) i).trans ((hB q hq).trans (le_max_left _ _))
    fin_cases axis
    · simp [phaseRate,hproj]
    · simpa [phaseRate,hproj] using hcomp 1
    · simpa [phaseRate,hproj] using hcomp 0
    · simp [phaseRate,hproj]
  have hfirst (i : Fin 3) :
      |coordDeriv (fun p=>boundaryT1 d (boundaryPoint p) i)
        (extendPoint q y) axis|≤max B 0 := by
    rw [coordDeriv_eq (phase_has_coord_derivatives d (extendPoint q y) ho' axis i),
      abs_mul,hproj]
    exact (mul_le_mul_of_nonneg_left (phase_component_bounds d q ho i).2
      (abs_nonneg _)).trans (by simpa using hrate)
  obtain ⟨ht1,ht2⟩ := phase_component_bounds d q ho k
  refine ⟨ht1,ht2,hfirst k,?_⟩
  fin_cases k
  · have he : (fun p:Point=>boundaryT2 d (boundaryPoint p) 0)=
        (fun _:Point=>(0:ℝ)) := by
      ext p
      simp [boundaryT2,M2,Pi.smul_apply]
    change |coordDeriv (fun p=>boundaryT2 d (boundaryPoint p) 0) (extendPoint q y) axis|≤max B 0
    rw [he]
    change |deriv (fun _:ℝ=>(0:ℝ)) ((extendPoint q y) axis)|≤max B 0
    rw [deriv_const,abs_zero]
    exact le_max_right B 0
  · have he : (fun p:Point=>boundaryT2 d (boundaryPoint p) 1)=
        (fun p:Point=>-boundaryT1 d (boundaryPoint p) 2) := by
      ext p
      simp [boundaryT1,boundaryT2,M1,M2,Pi.smul_apply]
    change |coordDeriv (fun p=>boundaryT2 d (boundaryPoint p) 1) (extendPoint q y) axis|≤max B 0
    rw [he,coordDeriv_eq (hasCoordDeriv_neg
      (phase_has_coord_derivatives d (extendPoint q y) ho' axis 2)),abs_neg]
    simpa only [coordDeriv_eq
      (phase_has_coord_derivatives d (extendPoint q y) ho' axis 2)] using hfirst 2
  · have he : (fun p:Point=>boundaryT2 d (boundaryPoint p) 2)=
        (fun p:Point=>boundaryT1 d (boundaryPoint p) 1) := by
      ext p
      simp [boundaryT1,boundaryT2,M1,M2,Pi.smul_apply]
    change |coordDeriv (fun p=>boundaryT2 d (boundaryPoint p) 2) (extendPoint q y) axis|≤max B 0
    rw [he]
    exact hfirst 1

end KWOrdinaryReferenceBounds
