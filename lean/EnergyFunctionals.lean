import PerturbationFields
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Staged target energy on total coefficient fields, integrated only over the
physical open half-space. The caller supplies the actual aligned pullback.
The finite sums use the Euclidean coefficient metric, not a Pi or operator norm.
The energy is the nonnegative extended square root of its squared integral.
No completion, inverse estimate, or uniqueness theorem is constructed here. -/
noncomputable section
open scoped ContDiff
namespace KWTargetEnergy
open KWTargetPerturbation MeasureTheory Filter
open KWStaticKWDerivatives (coordDeriv)
open scoped ENNReal Topology

def halfSpaceMeasure : Measure Point := volume.restrict halfSpace

def fieldDensity (A : Field) (p : Point) : ℝ :=
  ∑ i : Fin 4, ∑ k : Fin 3,
    ((∑ axis : Fin 4, (coordDeriv (fun q => A q i k) p axis)^2)
      + (A p i k / p 3)^2)

def density (v : Correction) (p : Point) : ℝ :=
  fieldDensity v.1 p + fieldDensity v.2 p

def energySquared (v : Correction) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (density v p) ∂halfSpaceMeasure

/-- The exponent `1/2` is the extended nonnegative square root, including infinity. -/
def energy (v : Correction) : ℝ≥0∞ := energySquared v ^ (1 / 2 : ℝ)

def weight (epsilon y : ℝ) : ℝ := (y / (1 + y)) ^ epsilon

def weightedCorrection (epsilon : ℝ) (v : Correction) : Correction :=
  ((fun p i k => (weight epsilon (p 3))⁻¹ * v.1 p i k),
   (fun p i k => (weight epsilon (p 3))⁻¹ * v.2 p i k))

/-- Differentiate the weighted field itself; the weight derivative is retained. -/
def weightedEnergy (epsilon : ℝ) (v : Correction) : ℝ≥0∞ :=
  energy (weightedCorrection epsilon v)

def FiniteEnergy (v : Correction) : Prop := energy v < ⊤

/-- An actual sequence of smooth compact interior fields, not a formal completion. -/
def CoreApproximable (v : Correction) : Prop :=
  ∃ sequence : ℕ → Correction,
    (∀ n, ContDiff ℝ (∞ : WithTop ℕ∞) (correctionValue (sequence n)) ∧
      HasCompactSupport (correctionValue (sequence n)) ∧
      tsupport (correctionValue (sequence n)) ⊆ halfSpace) ∧
    Tendsto (fun n => energy (subtractCorrection (sequence n) v)) atTop (𝓝 0)

private theorem halfSpace_open : IsOpen halfSpace := by
  exact isOpen_lt continuous_const (continuous_apply 3)

private theorem coordDeriv_zero (p : Point) (axis : Fin 4) :
    coordDeriv (fun _ : Point => (0 : ℝ)) p axis = 0 := by
  exact deriv_const _ _

private theorem density_zero (p : Point) : density (0 : Correction) p = 0 := by
  simp [density, fieldDensity, coordDeriv_zero]

theorem density_nonneg (v : Correction) (p : Point) : 0 ≤ density v p := by
  unfold density fieldDensity
  positivity

theorem energy_zero : energy (0 : Correction) = 0 := by
  simp only [energy, energySquared, density_zero, ENNReal.ofReal_zero, lintegral_zero]
  exact ENNReal.zero_rpow_of_pos (by norm_num)

theorem weighted_zero (epsilon : ℝ) : weightedEnergy epsilon (0 : Correction) = 0 := by
  have h : weightedCorrection epsilon (0 : Correction) = 0 := by
    ext p i k <;> simp [weightedCorrection]
  rw [weightedEnergy, h, energy_zero]

theorem core_zero : CoreApproximable (0 : Correction) := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro n
    change ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : Point => (0 : KWStaticKWAlgebra.Fields ×
      KWStaticKWAlgebra.Fields)) ∧ _
    constructor
    · exact contDiff_const
    constructor
    · change IsCompact (tsupport (0 : Point → KWStaticKWAlgebra.Fields ×
        KWStaticKWAlgebra.Fields))
      simp [tsupport]
    · change tsupport (0 : Point → KWStaticKWAlgebra.Fields ×
        KWStaticKWAlgebra.Fields) ⊆ halfSpace
      simp [tsupport]
  · simp [subtractCorrection, energy_zero]

private theorem coordDeriv_fderiv (f : Point → ℝ) (p : Point) (axis : Fin 4)
    (hf : DifferentiableAt ℝ f p) :
    coordDeriv f p axis = fderiv ℝ f p (coordinateVector axis) := by
  have hline : HasDerivAt (fun t : ℝ => Function.update p axis t)
      (coordinateVector axis) (p axis) := by
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hj : j = axis
    · subst j
      simpa [coordinateVector] using hasDerivAt_id (p axis)
    · simpa [coordinateVector, Function.update_of_ne hj, Pi.single_eq_of_ne hj] using
        hasDerivAt_const (p axis) (p j)
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (p axis) hline (by simp)
  exact h.deriv

private theorem coordinateDerivative_continuousOn (f : Point → ℝ)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f halfSpace) (axis : Fin 4) :
    ContinuousOn (fun p => coordDeriv f p axis) halfSpace := by
  have h := (hf.continuousOn_fderiv_of_isOpen halfSpace_open (by simp)).clm_apply
    (continuousOn_const : ContinuousOn (fun _ : Point => coordinateVector axis) halfSpace)
  apply h.congr
  intro p hp
  exact coordDeriv_fderiv f p axis
    ((hf.differentiableOn (by simp) p hp).differentiableAt
      (halfSpace_open.mem_nhds hp))

private theorem fieldDensity_continuousOn (A : Field)
    (hA : ContDiffOn ℝ (∞ : WithTop ℕ∞) A halfSpace) : ContinuousOn (fieldDensity A) halfSpace := by
  classical
  unfold fieldDensity
  apply continuousOn_finset_sum
  intro i hi
  apply continuousOn_finset_sum
  intro k hk
  have hc : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p => A p i k) halfSpace :=
    (contDiffOn_pi.mp ((contDiffOn_pi.mp hA) i)) k
  apply ContinuousOn.add
  · apply continuousOn_finset_sum
    intro axis ha
    exact (coordinateDerivative_continuousOn _ hc axis).pow 2
  · apply ContinuousOn.pow
    exact hc.continuousOn.div (continuous_apply 3).continuousOn
      (fun p hp => ne_of_gt hp)

theorem density_aemeasurable (v : Correction) (hv : SmoothCorrection v) :
    AEMeasurable (fun p => ENNReal.ofReal (density v p)) halfSpaceMeasure := by
  have hA : ContDiffOn ℝ (∞ : WithTop ℕ∞) v.1 halfSpace := hv.fst
  have hB : ContDiffOn ℝ (∞ : WithTop ℕ∞) v.2 halfSpace := hv.snd
  have hd : ContinuousOn (density v) halfSpace :=
    (fieldDensity_continuousOn v.1 hA).add (fieldDensity_continuousOn v.2 hB)
  exact (ENNReal.continuous_ofReal.comp_continuousOn hd).aemeasurable
    halfSpace_open.measurableSet

theorem weighted_smooth (epsilon : ℝ) (v : Correction) (hv : SmoothCorrection v) :
    SmoothCorrection (weightedCorrection epsilon v) := by
  have hy : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : Point => p 3) halfSpace :=
    (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn
  have hden : ∀ p ∈ halfSpace, 1 + p 3 ≠ 0 := by
    intro p hp
    have : 0 < p 3 := hp
    linarith
  have hratio := hy.div (contDiffOn_const.add hy) hden
  have hratio_pos : ∀ p ∈ halfSpace, 0 < p 3 / (1 + p 3) := by
    intro p hp
    exact div_pos hp (by linarith [show 0 < p 3 from hp])
  have hw := hratio.rpow_const_of_ne (p := epsilon)
    (fun p hp => ne_of_gt (hratio_pos p hp))
  have hinv := hw.inv (fun p hp => ne_of_gt (Real.rpow_pos_of_pos (hratio_pos p hp) epsilon))
  have hs : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p => (weight epsilon (p 3))⁻¹ • correctionValue v p)
      halfSpace := hinv.smul hv
  simpa only [SmoothCorrection, weightedCorrection, correctionValue,
    Prod.smul_mk, Pi.smul_apply, smul_eq_mul, weight] using hs

end KWTargetEnergy
