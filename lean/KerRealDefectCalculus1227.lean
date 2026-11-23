import KerRealJoinObjects796
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealDefectCalculus1227
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

theorem spatialH_open : IsOpen spatialH :=
  isOpen_lt continuous_const (continuous_apply 2)

theorem scd_eq_fderiv {g : SpatialPoint → ℝ} {z : SpatialPoint}
    (hg : DifferentiableAt ℝ g z) (j : Fin 3) :
    spatialCoordDeriv g z j = fderiv ℝ g z (Pi.single j 1) := by
  have h := hg.hasFDerivAt.comp_hasDerivAt_of_eq (z j)
    (hasDerivAt_update z j (z j)) (Function.update_eq_self j z).symm
  exact h.deriv

theorem scd_smooth {g : SpatialPoint → ℝ}
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH) (j : Fin 3) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => spatialCoordDeriv g z j) spatialH := by
  have hd := (contDiffOn_infty_iff_fderiv_of_isOpen spatialH_open).mp hg
  apply (hd.2.clm_apply (contDiffOn_const (c := Pi.single j (1 : ℝ)))).congr
  intro z hz
  exact (scd_eq_fderiv ((hg.contDiffAt (spatialH_open.mem_nhds hz)).differentiableAt
    (by simp)) j)

theorem pair_component_smooth {g : SpatialPoint → PairValue} (hg : PairSmooth g)
    (k : Fin 2) : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => g z k) spatialH :=
  (contDiffOn_piLp (2 : ENNReal)).mp hg k

theorem pair_derivative_component_smooth {g : SpatialPoint → PairValue}
    (hg : PairSmooth g) (j : Fin 3) (k : Fin 2) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => pairDerivative g j z k) spatialH := by
  exact scd_smooth (pair_component_smooth hg k) j

theorem pair_smooth {g h : SpatialPoint → ℝ}
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH)
    (hh : ContDiffOn ℝ (∞ : WithTop ℕ∞) h spatialH) :
    PairSmooth (fun z => pair (g z) (h z)) := by
  apply (contDiffOn_piLp (2 : ENNReal)).mpr
  intro k
  fin_cases k <;> simpa [pair] using (by assumption)

theorem co_smooth {f : Field} (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (s : Fin 5) (k : ℕ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (co s k f) spatialH := by
  exact hf.inner ℝ contDiffOn_const

theorem weight_smooth (d : Data) (hs : KWMinimumTarget.ScalarSmooth d) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (weight d) spatialH := by
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : SpatialPoint => (z 0, z 1, z 2)) :=
    (contDiff_apply ℝ ℝ 0).prodMk
      ((contDiff_apply ℝ ℝ 1).prodMk (contDiff_apply ℝ ℝ 2))
  have hu := hs.comp hc.contDiffOn (by intro z hz; exact hz)
  exact hu.exp

theorem polyP_smooth (d : Data) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (polyP d) spatialH := by
  exact (((contDiff_apply ℝ ℝ 0).pow 2).sub
    ((contDiff_apply ℝ ℝ 1).pow 2)).contDiffOn.sub contDiffOn_const

theorem polyQ_smooth :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) polyQ spatialH := by
  exact ((contDiff_const.mul (contDiff_apply ℝ ℝ 0)).mul
    (contDiff_apply ℝ ℝ 1)).contDiffOn

end KerRealDefectCalculus1227
