import A3EuclideanInteriorEntry
import WeakScalarData
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Component-local L2 follows from the original EuclideanEntry, retaining
the same physical field and the same supplied weak derivative slots. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakEntry
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3EuclideanInteriorEntry
open KWA3EuclideanCoordinates MeasureTheory Set
open scoped ENNReal

def euclideanSlot (a : Slot) : FieldIndex := (decide (a.1=0),a.2.1,a.2.2)

theorem coefficient_euclidean (v : Correction) (p : Point) (a : Slot) :
    coefficient v p a=euclideanState (correctionValue v p) (euclideanSlot a) := by
  rcases a with ⟨b,i,k⟩
  fin_cases b <;> simp [coefficient,euclideanSlot,euclideanState_apply,correctionValue]

theorem component_memLp (v : Correction) (mu : Measure Point) (p : ℝ≥0∞)
    (hv : MemLp (euclideanState ∘ correctionValue v) p mu) (a : Slot) :
    MemLp (fun q=>coefficient v q a) p mu := by
  have h := (PiLp.proj (𝕜:=ℝ) 2 (fun _ : FieldIndex=>ℝ) (euclideanSlot a)).comp_memLp' hv
  simpa only [Function.comp_def,PiLp.proj_apply,←coefficient_euclidean] using h

theorem entry_component_local_l2 (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0≤nu) (X : EnergyCarrier nu) (hentry : EuclideanEntry d s nu hnu X)
    (K : Set Point) (hK : IsCompact K) (a : Slot) :
    MemLp (fun p=>coefficient (physicalField d s nu X) p a) 2
      (halfSpaceMeasure.restrict K) := by
  have hfinite : halfSpaceMeasure K<⊤ :=
    lt_of_le_of_lt (Measure.restrict_apply_le halfSpace K) hK.measure_lt_top
  letI : IsFiniteMeasure (halfSpaceMeasure.restrict K) :=
    isFiniteMeasure_restrict.mpr hfinite.ne
  exact (component_memLp _ _ 4 (hentry.2.2.1 K hK) a).mono_exponent (by norm_num)

theorem entry_derivative_local_l2 (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0≤nu) (X : EnergyCarrier nu) (hentry : EuclideanEntry d s nu hnu X)
    (K : Set Point) (hK : IsCompact K) (i : Fin 4) (a : Slot) :
    MemLp (fun p=>physicalWeakDerivative d s nu hnu X p i a) 2
      (halfSpaceMeasure.restrict K) := hentry.2.1 K hK i a

end KWWeakEntry
