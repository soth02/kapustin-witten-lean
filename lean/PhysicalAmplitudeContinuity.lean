import GeneralSpatialDerivatives
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Joint continuity of the actual finite-root integral amplitude. The finite
moment recurrence proves continuity without an assumed parameter-integral rule.
No joint second differentiability or comparison principle is asserted. -/
noncomputable section
namespace KWPhysicalAmplitudeContinuity
open KWGeometryBounds KWPhysicalPairCoefficient

/-- Right-nested coordinates: x = p.1, w = p.2.1, y = p.2.2. -/
abbrev Point := ℝ × ℝ × ℝ

def positiveHalfSpace : Set Point := {p | 0 < p.2.2}

theorem radius_continuous (c : ℝ × ℝ) :
    Continuous (fun p : Point => radius p.1 p.2.1 p.2.2 c.1 c.2) := by
  unfold radius
  exact Real.continuous_sqrt.comp
    ((((continuous_fst.sub continuous_const).pow 2).add
      (((continuous_fst.comp continuous_snd).sub continuous_const).pow 2)).add
        ((continuous_snd.comp continuous_snd).pow 2))

/-- The actual t^k moment, using the already proved finite-product integral definition. -/
def moment (centers : List (ℝ × ℝ)) (k : ℕ) (p : Point) : ℝ :=
  KWGeneralSpatialDerivatives.moment centers
    (fun c _ => radius p.1 p.2.1 p.2.2 c.1 c.2) (fun _ => p.2.2) k 0

theorem moment_cons (c : ℝ × ℝ) (centers : List (ℝ × ℝ)) (k : ℕ) (p : Point) :
    moment (c::centers) k p = radius p.1 p.2.1 p.2.2 c.1 c.2 * moment centers k p +
      p.2.2 * moment centers (k+1) p :=
  KWGeneralSpatialDerivatives.moment_cons c centers _ _ k 0

/-- Continuity holds jointly in all three coordinates, for each finite moment. -/
theorem moment_continuous (centers : List (ℝ × ℝ)) (k : ℕ) :
    Continuous (moment centers k) := by
  induction centers generalizing k with
  | nil =>
    change Continuous (fun _ : Point =>
      ∫ t, t^k * (1:ℝ) ∂KWIntervalVariance.intervalMeasure)
    exact continuous_const
  | cons c centers ih =>
    have he : moment (c::centers) k = fun p : Point =>
        radius p.1 p.2.1 p.2.2 c.1 c.2 * moment centers k p +
          p.2.2 * moment centers (k+1) p := funext (moment_cons c centers k)
    rw [he]
    exact ((radius_continuous c).mul (ih k)).add
      ((continuous_snd.comp continuous_snd).mul (ih (k+1)))

theorem fullAmplitude_eq_moment (centers : List (ℝ × ℝ)) (p : Point) :
    fullAmplitude centers p.1 p.2.1 p.2.2 = (p.2.2/2) * moment centers 0 p := by
  unfold fullAmplitude moment KWGeneralSpatialDerivatives.moment
  simp only [KWPolarizedWeight.physicalWeight, KWPolarizedWeight.productWeight,
    List.map_map, Function.comp_def, pow_zero, one_mul]

/-- The full physical amplitude is continuous on all of three-dimensional space. -/
theorem fullAmplitude_continuous (centers : List (ℝ × ℝ)) :
    Continuous (fun p : Point => fullAmplitude centers p.1 p.2.1 p.2.2) := by
  have he : (fun p : Point => fullAmplitude centers p.1 p.2.1 p.2.2) =
      fun p => (p.2.2/2) * moment centers 0 p := funext (fullAmplitude_eq_moment centers)
  rw [he]
  exact ((continuous_snd.comp continuous_snd).div_const 2).mul (moment_continuous centers 0)

/-- Positivity supplies the nonzero hypothesis for logarithmic continuity. -/
theorem log_fullAmplitude_continuousOn (centers : List (ℝ × ℝ)) :
    ContinuousOn (fun p : Point => Real.log (fullAmplitude centers p.1 p.2.1 p.2.2))
      positiveHalfSpace := by
  exact (fullAmplitude_continuous centers).continuousOn.log
    (fun p hp => ne_of_gt (fullAmplitude_positive centers p.1 p.2.1 p.2.2 hp))

#print axioms radius_continuous
#print axioms moment_continuous
#print axioms fullAmplitude_continuous
#print axioms log_fullAmplitude_continuousOn
end KWPhysicalAmplitudeContinuity
