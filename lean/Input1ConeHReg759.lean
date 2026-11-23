import Input1ConeHRegModel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace Input1ConeHReg

def pull (F : Space → V) (z : SpatialPoint) : V := F (chart.symm z)
def testJ (F : Space → V) (φ : SpatialPoint → ℝ) (j : Fin 3) (z : SpatialPoint) :=
  spatialCoordDeriv φ z j • coeff j (pull F z)
def testV (F : Space → V) (φ : SpatialPoint → ℝ) (z : SpatialPoint) :=
  φ z • zeroth (chart.symm z) (pull F z)
def Local (F : Space → V) : Prop := ∀ K : Set SpatialPoint, IsCompact K → K ⊆ spatialH →
  MemLp (pull F) 2 (spatialMeasure.restrict K)
def Weak (F : Space → V) : Prop := ∀ φ : SpatialPoint → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ spatialH → (∀ j, Integrable (testJ F φ j) spatialMeasure) ∧
    Integrable (testV F φ) spatialMeasure ∧ (∑ j : Fin 3, ∫ z, testJ F φ j z ∂spatialMeasure) =
      ∫ z, testV F φ z ∂spatialMeasure
def encoded (L : V →L[ℝ] V) : U24 →L[ℝ] U24 :=
  (pack.toContinuousLinearEquiv.toContinuousLinearMap.comp L).comp pack.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem encoded_apply (L : V →L[ℝ] V) (v : V) : encoded L (pack v) = pack (L v) := by simp [encoded]
theorem encoded_elliptic (xi : SpatialPoint) (h : xi ≠ 0) :
    Function.Bijective (fun u : U24 => ∑ j : Fin 3, xi j • encoded (coeff j) u) := by
  have eq (u : U24) : (∑ j : Fin 3, xi j • encoded (coeff j) u) =
      pack (∑ j : Fin 3, xi j • coeff j (pack.symm u)) := by
    simp [encoded,map_sum,map_smul]
  simp_rw [eq]
  exact pack.bijective.comp ((elliptic xi h).comp pack.symm.bijective)

theorem encoded_smooth :
    ContDiffOn ℝ ∞ (fun z : SpatialPoint => encoded (zeroth (chart.symm z))) spatialH := by
  apply contDiffOn_clm_apply.mpr
  intro v
  have hv := (contDiffOn_clm_apply.mp zeroth_smooth) (pack.symm v)
  exact pack.toContinuousLinearEquiv.contDiff.comp_contDiffOn (hv.comp chart.symm.contDiff.contDiffOn (fun _ h => h))

/-- The 759 import is applied to the original eight-row fibre by reindexing all
twenty-four real entries. The representative returned here is in the original ambient fibre. -/
theorem apply759 (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity) (F : Space → V)
    (hL : Local F) (hW : Weak F) :
    ∃ G : Space → V, ContDiffOn ℝ ∞ G {q : Space | 0 < q 2} ∧
      ∀ᵐ z ∂spatialMeasure, F ((WithLp.equiv 2 (Fin 3 → ℝ)).symm z) =
        G ((WithLp.equiv 2 (Fin 3 → ℝ)).symm z) := by
  let f : SpatialPoint → U24 := fun z => pack (pull F z)
  obtain ⟨g,hg,he⟩ := hReg 24 (fun j => encoded (coeff j)) encoded_elliptic
    (fun z => encoded (zeroth (chart.symm z))) encoded_smooth f
    (fun K hc hs => pack.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' (hL K hc hs)) (by
      intro φ hc hcomp hs
      obtain ⟨hj,hv,heq⟩ := hW φ hc hcomp hs
      have line (j : Fin 3) (z : SpatialPoint) :
          spatialCoordDeriv φ z j • encoded (coeff j) (f z) = pack (testJ F φ j z) := by
        simp only [f,testJ,encoded_apply,map_smul]
      have pot (z : SpatialPoint) : φ z • encoded (zeroth (chart.symm z)) (f z) = pack (testV F φ z) := by
        simp only [f,testV,encoded_apply,map_smul]
      simp_rw [line,pot]
      refine ⟨fun j => pack.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp (hj j),
        pack.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hv,?_⟩
      have commute (b : SpatialPoint → V) : (∫ z, pack (b z) ∂spatialMeasure) =
          pack (∫ z, b z ∂spatialMeasure) := pack.toLinearIsometry.integral_comp_comm b
      simp only [commute, ← map_sum, heq]
      )
  refine ⟨fun q => pack.symm (g (chart q)),pack.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (hg.comp chart.contDiff.contDiffOn (fun _ h => h)),?_⟩
  filter_upwards [he] with z hz
  change pull F z = pack.symm (g z)
  exact pack.injective (by simpa only [pack.apply_symm_apply] using hz)

end Input1ConeHReg
