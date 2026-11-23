import Input1ConeHReg759
import Mathlib.Analysis.Calculus.Deriv.Pi
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace Input1ConeHReg

noncomputable def nativeOpen : Set Space := {q | 0 < q 2}
def nativeMeasure : Measure Space := volume.restrict nativeOpen
def NativeLocal (F : Space → V) : Prop :=
  ∀ K : Set Space, IsCompact K → K ⊆ nativeOpen → MemLp F 2 (volume.restrict K)
def NativeWeak (F : Space → V) : Prop := ∀ φ : Space → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ nativeOpen →
    (∀ j, Integrable (fun q => fderiv ℝ φ q (sigma j) • coeff j (F q)) nativeMeasure) ∧
    Integrable (fun q => φ q • zeroth q (F q)) nativeMeasure ∧
    (∑ j : Fin 3, ∫ q, fderiv ℝ φ q (sigma j) • coeff j (F q) ∂nativeMeasure) =
      ∫ q, φ q • zeroth q (F q) ∂nativeMeasure

theorem chart_restrict (S : Set Space) : MeasurePreserving chart.symm
    (volume.restrict (chart.symm ⁻¹' S)) (volume.restrict S) := by
  have h : MeasurePreserving chart.symm (volume : Measure SpatialPoint) (volume : Measure Space) :=
    PiLp.volume_preserving_equiv_symm (Fin 3)
  refine ⟨h.measurable,?_⟩
  have emb : MeasurableEmbedding chart.symm := chart.symm.toHomeomorph.measurableEmbedding
  rw [← emb.restrict_map,h.map_eq]

theorem chart_measure : MeasurePreserving chart.symm spatialMeasure nativeMeasure := chart_restrict nativeOpen

theorem native_local (F : Space → V) (hf : NativeLocal F) : Local F := by
  intro K hc hs
  let S := chart ⁻¹' K
  have he : S = chart.symm '' K := by
    ext x; constructor
    · intro hx; exact ⟨chart x,hx,chart.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩; simpa [S] using hy
  have hS : IsCompact S := he ▸ hc.image chart.symm.continuous
  have hsub : S ⊆ nativeOpen := fun x hx => hs hx
  have hp := (hf S hS hsub).comp_measurePreserving (chart_restrict S)
  have hK : chart.symm ⁻¹' S = K := by ext z; simp [S]
  rw [spatialMeasure,Measure.restrict_restrict_of_subset hs]
  simpa only [hK] using hp

theorem coord_test (φ : SpatialPoint → ℝ) (hf : ContDiff ℝ ∞ φ) (z : SpatialPoint) (j : Fin 3) :
    spatialCoordDeriv φ z j = fderiv ℝ (φ ∘ chart) (chart.symm z) (sigma j) := by
  have hd := (hf.differentiable (by simp) z).hasFDerivAt
  have hline : HasDerivAt (fun s => φ (Function.update z j s))
      (fderiv ℝ φ z (Pi.single j 1)) (z j) := hd.comp_hasDerivAt_of_eq _ (hasDerivAt_update z j (z j))
        (by simp)
  have hmap : fderiv ℝ (φ ∘ chart) (chart.symm z) = (fderiv ℝ φ z).comp chart.toContinuousLinearMap :=
    ((show HasFDerivAt φ (fderiv ℝ φ z) (chart (chart.symm z)) by
      simpa only [chart.apply_symm_apply] using hd).comp (chart.symm z) chart.hasFDerivAt).fderiv
  have hvec : chart (sigma j) = Pi.single j (1:ℝ) := by
    ext k; simp [chart,sigma,EuclideanSpace.single_apply,Pi.single_apply,eq_comm]
  change deriv (fun s => φ (Function.update z j s)) (z j) = _
  rw [hline.deriv,hmap,ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ φ z) hvec.symm

theorem native_weak (F : Space → V) (hw : NativeWeak F) : Weak F := by
  intro φ hφ hcomp hs
  let φs : Space → ℝ := φ ∘ chart
  have hts : tsupport φs = chart ⁻¹' tsupport φ := by
    change closure (chart ⁻¹' Function.support φ) = chart ⁻¹' closure (Function.support φ)
    exact (chart.toHomeomorph.preimage_closure _).symm
  have hsub : tsupport φs ⊆ nativeOpen := hts ▸ (fun _ hx => hs hx)
  obtain ⟨hj,hv,he⟩ := hw φs (hφ.comp chart.contDiff) (hcomp.comp_homeomorph chart.toHomeomorph) hsub
  let J (j : Fin 3) (q : Space) := fderiv ℝ φs q (sigma j) • coeff j (F q)
  let B (q : Space) := φs q • zeroth q (F q)
  have eqJ (j : Fin 3) : testJ F φ j = J j ∘ chart.symm := by
    funext z; exact congrArg (fun a : ℝ => a • coeff j (pull F z)) (coord_test φ hφ z j)
  have eqB : testV F φ = B ∘ chart.symm := by
    funext z; simp only [testV,B,pull,φs,Function.comp_apply,chart.apply_symm_apply]
  simp only [eqJ,eqB]
  have mp := chart_measure
  have emb := chart.symm.toHomeomorph.measurableEmbedding
  refine ⟨fun j => (mp.integrable_comp_emb emb).mpr (hj j), (mp.integrable_comp_emb emb).mpr hv,?_⟩
  have transfer (k : Space → V) : (∫ z, (k ∘ chart.symm) z ∂spatialMeasure) =
      ∫ q, k q ∂nativeMeasure := mp.integral_comp emb k
  simp only [transfer]; exact he

theorem nativeApply (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity) (F : Space → V)
    (hf : NativeLocal F) (hw : NativeWeak F) :
    ∃ G : Space → V, ContDiffOn ℝ ∞ G nativeOpen ∧
      ∀ᵐ z ∂spatialMeasure, F ((WithLp.equiv 2 (Fin 3 → ℝ)).symm z) =
        G ((WithLp.equiv 2 (Fin 3 → ℝ)).symm z) :=
  apply759 hReg F (native_local F hf) (native_weak F hw)

end Input1ConeHReg
