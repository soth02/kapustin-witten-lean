import A3GaugeDifferential
import A4NahmConnection
import A3RotationPhysical

/-! Genuine first derivatives of the SAME homogeneously normalized field.
For the ordinary correction equation, the original source is rotated as a
source; identifying it with a newly gauged nonlinear background source is
unnecessary. These first-jet results therefore require no Maurer-Cartan step. -/
noncomputable section
namespace KWA3GaugeActualFirstJets
open KWStaticKWAlgebra KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWA4FrameExtraction KWA4NahmRotation KWA3GaugeRotation KWA3RotationSmooth
open KWA3GaugeDifferential KWA4NahmConnection Filter Set
open scoped Topology
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

private theorem matrix_action_differentiable {U : BoundaryPoint → Rot} {q : BoundaryPoint}
    (hU : DifferentiableAt ℝ U q) (w : Vec) :
    DifferentiableAt ℝ (fun z => (U z).mulVec w) q := by
  apply differentiableAt_pi.mpr
  intro i
  change DifferentiableAt ℝ (fun z => ∑j : Fin 3,U z i j*w j) q
  apply DifferentiableAt.sum
  intro j _
  exact (differentiableAt_pi.mp (differentiableAt_pi.mp hU i) j).mul_const (w j)

/-- Arbitrary actual boundary curves are allowed, including compositions with
inverseBoundary. Their derivative xi is retained, so the physical-coordinate
Jacobian is never silently dropped. -/
theorem small_inverse_action_curve (d : Data) (hd : ValidData d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀g : ℝ → BoundaryPoint,∀v : ℝ → Vec,∀xi : BoundaryPoint,∀dv : Vec,∀t : ℝ,
      HasDerivAt g xi t → HasDerivAt v dv t → g t∈ordinaryBoundary d →
      HasDerivAt (fun x => inverseLinear d s (g x) (v x))
        (inverseLinear d s (g t) dv+
          KWStaticKWAlgebra.bracket
            (inverseLinear d s (g t) (∑i : Fin 3,xi i • ordinaryB d s (g t) i))
            (inverseLinear d s (g t) (v t))) t := by
  obtain ⟨rg,hrg,hgeom⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨rl,hrl,hl⟩ := small_actual_lie_actions d hd
  refine ⟨min rg rl,lt_min hrg hrl,?_⟩
  intro s hs g v xi dv t hg hv hq
  have hgs := hgeom s (hs.trans_le (min_le_left _ _))
  have hUs := nahmRotation_smooth d s hgs.2.1
  have hU : DifferentiableAt ℝ (nahmRotation d s) (g t) :=
    ((hUs (g t) hq).differentiableWithinAt (by simp)).differentiableAt ((ordinary_open d).mem_nhds hq)
  let D : Rot := fderiv ℝ (nahmRotation d s) (g t) xi
  have hUc : HasDerivAt (fun x => nahmRotation d s (g x)) D t :=
    hU.hasFDerivAt.comp_hasDerivAt t hg
  have he : ∀ᶠx in 𝓝 t,g x∈ordinaryBoundary d :=
    hg.continuousAt.eventually ((ordinary_open d).mem_nhds hq)
  have ho : ∀ᶠx in 𝓝 t,(nahmRotation d s (g x)).transpose*nahmRotation d s (g x)=1 := by
    filter_upwards [he] with x hx
    exact nahmRotation_orthogonal d s (g x) hx (hgs.2.2 (g x)).1
  have hD : ∀w : Vec,D.mulVec w =
      -KWStaticKWAlgebra.bracket (∑i : Fin 3,xi i • ordinaryB d s (g t) i)
        ((nahmRotation d s (g t)).mulVec w) := by
    intro w
    have ha := matrix_action_curve (fun x => nahmRotation d s (g x)) (fun _ => w)
      D 0 t hUc (hasDerivAt_const _ _)
    simp only [Matrix.mulVec_zero,add_zero] at ha
    have hc := (matrix_action_differentiable hU w).hasFDerivAt.comp_hasDerivAt t hg
    have hh := ha.unique hc
    rw [nahmRotation_parallel d hd s hgs.1 hgs.2.1 (g t) hq xi w] at hh
    exact hh
  exact inverse_action_curve (fun x => nahmRotation d s (g x)) v D dv
    (∑i : Fin 3,xi i • ordinaryB d s (g t) i) t hUc hv ho hD
    (hl s (hs.trans_le (min_le_right _ _)) (g t) hq).2.1

open KWA3RotationPhysical
open KWStaticKWReconstruction (derivatives)

def chartPoint (d : Data) (s : Amplitude) (p : Point) : BoundaryPoint :=
  inverseBoundary d s (boundaryPoint p)

def normalizeField (d : Data) (s : Amplitude) (v : Field) : Field :=
  fun p j => inverseLinear d s (chartPoint d s p) (v p j)

/-- The physical derivative direction includes the inverse boundary Jacobian.
This is the right logarithmic gauge rate of the inverse action. -/
def physicalGaugeRate (d : Data) (s : Amplitude) (p : Point) : Fields := fun i =>
  inverseLinear d s (chartPoint d s p)
    (∑j : Fin 3,(fderiv ℝ (chartPoint d s) p (coordinateVector i)) j •
      ordinaryB d s (chartPoint d s p) j)

private theorem coordinate_line (p : Point) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => Function.update p i t) (coordinateVector i) (p i) := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases hj : j=i
  · subst j; simpa [coordinateVector] using hasDerivAt_id (p i)
  · simpa [coordinateVector,Function.update_of_ne hj,Pi.single_eq_of_ne hj] using
      hasDerivAt_const (p i) (p j)

private theorem field_coordinate_curve (v : Field) (p : Point)
    (hv : DifferentiableAt ℝ v p) (i j : Fin 4) :
    HasDerivAt (fun t => v (Function.update p i t) j) (derivatives v p i j) (p i) := by
  have h := (differentiableAt_pi.mp hv j).hasFDerivAt.comp_hasDerivAt_of_eq
    (p i) (coordinate_line p i) (by simp)
  convert h using 1
  ext k
  exact (hasDerivAt_pi.mp h k).deriv

/-- The actual canonical coordinate derivatives of the same homogeneous
physical field match the finite homogeneousJets construction. The only field
premise is genuine differentiability; no derivative array identity is supplied. -/
theorem small_actual_homogeneous_jets (d : Data) (hd : ValidData d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho → ∀v : Field,∀p : Point,
      boundaryPoint p∈physicalOrdinary d s → DifferentiableAt ℝ v p →
      derivatives (normalizeField d s v) p =
        KWA3GaugeJet.homogeneousJets (inverseLinear d s (chartPoint d s p))
          (physicalGaugeRate d s p) (v p) (derivatives v p) := by
  obtain ⟨rc,hrc,hc⟩ := small_inverse_action_curve d hd
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨min rc rg,lt_min hrc hrg,?_⟩
  intro s hs v p hp hv
  have hgeom := (hg s (hs.trans_le (min_le_right _ _))).1
  have hq : DifferentiableAt ℝ (chartPoint d s) p :=
    ((inverseBoundary_smooth d s hgeom).comp boundaryPoint_smooth).differentiable (by simp) p
  ext i j k
  have hline := coordinate_line p i
  have hqc := hq.hasFDerivAt.comp_hasDerivAt_of_eq (p i) hline (by simp)
  have hvc := field_coordinate_curve v p hv i j
  have hh := hc s (hs.trans_le (min_le_left _ _))
    (fun t => chartPoint d s (Function.update p i t))
    (fun t => v (Function.update p i t) j)
    (fderiv ℝ (chartPoint d s) p (coordinateVector i))
    (derivatives v p i j) (p i) hqc hvc (by simpa using hp)
  have hh' := (hasDerivAt_pi.mp hh k).deriv
  simpa only [Function.update_eq_self] using hh'

def normalizeCorrection (d : Data) (s : Amplitude) (v : Correction) : Correction :=
  (normalizeField d s v.1,normalizeField d s v.2)

def normalizeBackground (d : Data) (s : Amplitude) (B : Correction) : Correction :=
  (fun p i => normalizeField d s B.1 p i-physicalGaugeRate d s p i,normalizeField d s B.2)

/-- Actual Euclidean eight-row first variation covariance for the same
homogeneous correction and the correctly transformed original background.
Canonical derivatives and the actual inverse Nahm action are proved inputs
of this theorem, not separately assumed identities. -/
theorem small_actual_physicalLinear_covariance (d : Data) (hd : ValidData d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀B v : Correction,∀p : Point,boundaryPoint p∈physicalOrdinary d s →
      DifferentiableAt ℝ (correctionValue v) p →
      KWA1Operator.physicalLinear (normalizeBackground d s B) (normalizeCorrection d s v) p =
        fun r => inverseLinear d s (chartPoint d s p) (KWA1Operator.physicalLinear B v p r) := by
  obtain ⟨rj,hrj,hj⟩ := small_actual_homogeneous_jets d hd
  obtain ⟨rl,hrl,hl⟩ := small_actual_lie_actions d hd
  refine ⟨min rj rl,lt_min hrj hrl,?_⟩
  intro s hs B v p hp hv
  have ha := hj s (hs.trans_le (min_le_left _ _)) v.1 p hp hv.fst
  have hb := hj s (hs.trans_le (min_le_left _ _)) v.2 p hp hv.snd
  change KWPrincipalSymbol.orderedRows
    (KWA3GaugeJet.gaugeConnection (inverseLinear d s (chartPoint d s p)) (physicalGaugeRate d s p) (B.1 p))
    (KWA3GaugeJet.mappedFields (inverseLinear d s (chartPoint d s p)) (B.2 p))
    (KWA3GaugeJet.mappedFields (inverseLinear d s (chartPoint d s p)) (v.1 p))
    (KWA3GaugeJet.mappedFields (inverseLinear d s (chartPoint d s p)) (v.2 p))
    (derivatives (normalizeField d s v.1) p) (derivatives (normalizeField d s v.2) p) = _
  rw [ha,hb]
  exact KWA3GaugeRows.linear_rows_covariance (inverseLinear d s (chartPoint d s p))
    (hl s (hs.trans_le (min_le_right _ _)) (chartPoint d s p) hp).2.1
    (physicalGaugeRate d s p) (B.1 p) (B.2 p) (v.1 p) (v.2 p)
    (derivatives v.1 p) (derivatives v.2 p)
end KWA3GaugeActualFirstJets



