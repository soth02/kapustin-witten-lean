import Input1FourierAEInversion
import KerRealA1InteriorRegularityImport759
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open MeasureTheory Filter
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open scoped FourierTransform ContDiff
namespace Input1FourierReconstruction

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Smoothness and inversion of every localized component, transported through the
actual product Lebesgue measure and assembled in the original finite-dimensional fibre. -/
theorem reconstruct {m : ℕ} (u : SpatialPoint → EuclideanSpace ℝ (Fin m))
    (h : ∀ i : Fin m,
      let v := fun w : Space => ((u ((WithLp.equiv 2 (Fin 3 → ℝ)) w) i : ℝ) : ℂ)
      Integrable v ∧ ∀ n : ℕ, Integrable (fun w : Space => ‖w‖ ^ n * ‖𝓕 v w‖)) :
    ∃ g : SpatialPoint → EuclideanSpace ℝ (Fin m), ContDiff ℝ ∞ g ∧ u =ᵐ[volume] g := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let w := fun (i : Fin m) (x : Space) => ((u (e x) i : ℝ) : ℂ)
  let F := fun i => 𝓕 (w i)
  let G := fun (i : Fin m) (x : Space) => 𝓕⁻ (F i) x
  have smooth (i : Fin m) : ContDiff ℝ ∞ (G i) := by
    have hft : ContDiff ℝ ∞ (𝓕 (F i)) :=
      Real.contDiff_fourierIntegral (N := ⊤) (fun n _ => (h i).2 n)
    have eG : G i = (𝓕 (F i)) ∘ Neg.neg := funext (Real.fourierIntegralInv_eq_fourierIntegral_neg _)
    rw [eG]
    exact hft.comp contDiff_neg
  have hae (i : Fin m) : w i =ᵐ[volume] G i := by
    apply ae_inversion (h i).1
    have h0 : Integrable (fun x => ‖F i x‖) := by simpa [F,w,e] using (h i).2 0
    exact (integrable_norm_iff (VectorFourier.fourierIntegral_continuous (L := innerₗ Space)
      Real.continuous_fourierChar continuous_inner (h i).1).aestronglyMeasurable).1 h0
  let g := fun x : SpatialPoint => (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i => (G i (e.symm x)).re)
  refine ⟨g, (EuclideanSpace.equiv (Fin m) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr (fun i => Complex.reCLM.contDiff.comp ((smooth i).comp e.symm.contDiff))), ?_⟩
  have hall := (ae_all_iff.mpr hae)
  have mapped := PiLp.volume_preserving_equiv_symm (ι := Fin 3) |>.quasiMeasurePreserving.ae hall
  filter_upwards [mapped] with x hx
  apply (EuclideanSpace.equiv (Fin m) ℝ).injective
  funext i
  exact congrArg Complex.re (hx i)

end Input1FourierReconstruction
