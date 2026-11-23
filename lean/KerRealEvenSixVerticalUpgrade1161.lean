import KerRealEvenSixReconstruction1161
import Mathlib.MeasureTheory.Measure.OpenPos

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
namespace KerRealEvenSixVerticalUpgrade1161
open KerRealEvenSixReconstruction1161 KWSequential713 KWJoinObjects796
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure

theorem spatialH_isOpen : IsOpen spatialH :=
  isOpen_lt continuous_const (continuous_apply 2)

theorem scd_eq_fderiv (G : SpatialPoint → ℝ)
    (hG : ContDiffOn ℝ (∞ : WithTop ℕ∞) G spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) (j : Fin 3) :
    spatialCoordDeriv G z j = fderiv ℝ G z (Pi.single j 1) := by
  have hl : HasDerivAt (fun t : ℝ => Function.update z j t)
      (Pi.single j (1 : ℝ)) (z j) := by
    apply hasDerivAt_pi.mpr
    intro k
    by_cases hk : k = j
    · subst k
      simpa using hasDerivAt_id (z j)
    · simpa [Function.update_of_ne hk, Pi.single_eq_of_ne hk] using
        hasDerivAt_const (z j) (z k)
  have hd : DifferentiableAt ℝ G z :=
    (hG.contDiffAt (spatialH_isOpen.mem_nhds hz)).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq (z j) hl (by simp)).deriv

theorem scd_continuousOn (G : SpatialPoint → ℝ)
    (hG : ContDiffOn ℝ (∞ : WithTop ℕ∞) G spatialH) (j : Fin 3) :
    ContinuousOn (fun z => spatialCoordDeriv G z j) spatialH := by
  have hc : ContinuousOn (fun z => fderiv ℝ G z (Pi.single j 1)) spatialH :=
    (hG.continuousOn_fderiv_of_isOpen spatialH_isOpen (by simp)).clm_apply continuousOn_const
  exact hc.congr (fun z hz => scd_eq_fderiv G hG z hz j)

theorem pairDerivative_continuousOn (F : SpatialPoint → PairValue)
    (hF : PairSmooth F) (j : Fin 3) :
    ContinuousOn (fun z => pairDerivative F j z) spatialH := by
  have hk := (contDiffOn_piLp (p := (2 : ENNReal))).mp hF
  exact (PiLp.continuous_equiv_symm 2 _).comp_continuousOn
    (continuousOn_pi.mpr (fun k => scd_continuousOn _ (hk k) j))

/-- This consumes the original target's smoothness clause; it does not discharge it.
No a.e.-to-every-fibre promotion is made without this regularity. -/
theorem phi_vertical_of_pairSmooth (hp : PrimitiveFubini) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure)
    (hphi : PairSmooth (phi f)) :
    ∀ z ∈ spatialH, pairDerivative (phi f) 2 z = pair (co 2 3 f z) (co 2 2 f z) := by
  intro z hz
  have hcurve : Continuous (fun q : Fin 2 → ℝ => (![q 0, q 1, z 2] : SpatialPoint)) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_const
  have hleft : Continuous (fun q : Fin 2 → ℝ => pairDerivative (phi f) 2 ![q 0, q 1, z 2]) :=
    (pairDerivative_continuousOn (phi f) hphi 2).comp_continuous hcurve (fun _ => hz)
  have hright : Continuous (fun q : Fin 2 → ℝ =>
      pair (co 2 3 f ![q 0, q 1, z 2]) (co 2 2 f ![q 0, q 1, z 2])) :=
    (primitive_input_smooth f hf).continuousOn.comp_continuous hcurve (fun _ => hz)
  have hae : (fun q : Fin 2 → ℝ => pairDerivative (phi f) 2 ![q 0, q 1, z 2]) =ᵐ[volume]
      (fun q => pair (co 2 3 f ![q 0, q 1, z 2]) (co 2 2 f ![q 0, q 1, z 2])) := by
    filter_upwards [phi_vertical_ae hp f hf hE] with q hq
    exact hq (z 2) hz
  have he := congrFun (Measure.eq_of_ae_eq hae hleft hright) ![z 0, z 1]
  have hz' : (![z 0, z 1, z 2] : SpatialPoint) = z := by
    ext j
    fin_cases j <;> rfl
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hz'] using he

end KerRealEvenSixVerticalUpgrade1161
