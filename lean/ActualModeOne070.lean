/-
Packet 070 PRIMARY target.

`d1_of_actual_mode_one070` admits the meridian trace of two ACTUAL charge-one KW core
slices -- objects of `KWA3SliceCore.SliceCore`, whose smoothness, compact support and
positive-height support are the physical core conditions -- to the frozen smooth complex
profile domain `KWPole066.D1Spec066`, and `actual_mode_one_improper_energy070` then
applies the accepted unconditional packet-069 energy theorem to that very profile.

Hypotheses, in full: two `SliceCore` fields, a positive common sampling radius, and the
DISCLOSED selected-mode law `ModeOneTrace070`.  Nothing about profile smoothness, collars,
pole extensions, derivative bounds, integrability or an energy sign is assumed.

Scope, honestly: this is the PROFILE energy of an actual trace.  It is NOT equality with
the physical sigma-plus integral, NOT a projection of an arbitrary core field onto the
mode-one subspace, NOT a statement about the opposite or higher modes, and NOT a Fourier
assembly.  Those remain open (see RESULT.md).
-/
import TraceInterior070
import TraceCollar070
import TracePole070

set_option autoImplicit false

noncomputable section

namespace KWActualModeOne070

open KWActual070 KWA3StaticSlices KWA3SliceCore

/-- **Primary admission theorem.**  The actual complexified meridian trace of a pair of
core slices obeying the positive mode-one rotation law lies in the frozen `D1` domain. -/
theorem d1_of_actual_mode_one070
    (vR vI : KWA3StaticSlices.SliceCorrection)
    (hR : KWA3SliceCore.SliceCore vR)
    (hI : KWA3SliceCore.SliceCore vI)
    (r : ℝ) (hr : 0 < r)
    (hm : ModeOneTrace070 vR vI r) :
    KWPole066.D1Spec066 (traceProfile070 vR vI r) :=
  ⟨KWTraceInterior070.traceProfile070_contDiffOn vR vI hR hI r,
   KWTraceCollar070.traceProfile070_collar vR vI hR hI r hr,
   KWTracePole070.traceProfile070_pole vR vI hR hI r hr hm⟩

/-- **The exact packet-069 three-clause corollary for the actual trace.** -/
theorem actual_mode_one_improper_energy070
    (vR vI : KWA3StaticSlices.SliceCorrection)
    (hR : KWA3SliceCore.SliceCore vR)
    (hI : KWA3SliceCore.SliceCore vI)
    (r : ℝ) (hr : 0 < r)
    (hm : ModeOneTrace070 vR vI r) :
    IntervalIntegrable (KWGlobal067.shifted067 (traceProfile070 vR vI r))
        MeasureTheory.volume 0 1 ∧
    0 ≤ KWGlobal067.Q067 (traceProfile070 vR vI r) ∧
    ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) delta, traceProfile070 vR vI r t = 0) ∧
      ∀ a ∈ Set.Ioo (0 : ℝ) delta,
        Filter.Tendsto
          (fun b => ∫ t in a..b, KWGlobal067.density067 (traceProfile070 vR vI r) t)
          (nhdsWithin (1 : ℝ) (Set.Iio 1))
          (nhds (KWGlobal067.Q067 (traceProfile070 vR vI r))) :=
  KWGlobal069.d1_improper_energy_nonneg069 (traceProfile070 vR vI r)
    (d1_of_actual_mode_one070 vR vI hR hI r hr hm)

end KWActualModeOne070

#print axioms KWActualModeOne070.d1_of_actual_mode_one070
#print axioms KWActualModeOne070.actual_mode_one_improper_energy070
