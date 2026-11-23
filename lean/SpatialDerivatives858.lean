import KerRealJoinObjects796
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices KWA3SliceCore KWSequential713 KWJoinObjects796 Filter
open KWRegularityImports
open scoped ContDiff Topology
namespace KerRealTypeIDerivatives858

theorem coord_hasDerivAt (F : SpatialPoint → ℝ) (z : SpatialPoint) (j : Fin 3)
    (hF : DifferentiableAt ℝ F z) :
    HasDerivAt (fun s => F (Function.update z j s))
      (fderiv ℝ F z (Pi.single j 1)) (z j) := by
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq (z j)
    (hasDerivAt_update z j (z j)) (by simp)
  exact h

theorem coord_eq_fderiv (F : SpatialPoint → ℝ) (z : SpatialPoint) (j : Fin 3)
    (hF : DifferentiableAt ℝ F z) :
    spatialCoordDeriv F z j = fderiv ℝ F z (Pi.single j 1) :=
  (coord_hasDerivAt F z j hF).deriv

theorem mixed_eq (F : SpatialPoint → ℝ) (z : SpatialPoint) (i j : Fin 3)
    (hF : ContDiffAt ℝ 2 F z) :
    spatialCoordDeriv (fun q => spatialCoordDeriv F q j) z i =
      fderiv ℝ (fderiv ℝ F) z (Pi.single i 1) (Pi.single j 1) := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ F) z := hF.fderiv_right (by norm_num)
  have hl := hc.differentiableAt (by norm_num)
  have hl' := hl.hasFDerivAt.comp_hasDerivAt_of_eq (z i)
    (hasDerivAt_update z i (z i)) (by simp)
  have heval := hl'.clm_apply (hasDerivAt_const (z i) (Pi.single j (1 : ℝ)))
  have hlocal : ∀ᶠ s in 𝓝 (z i), ContDiffAt ℝ 2 F (Function.update z i s) := by
    have ht := (hasDerivAt_update z i (z i)).continuousAt.tendsto
    simp only [Function.update_eq_self] at ht
    exact ht.eventually (hF.eventually (by norm_num))
  have he : (fun s => spatialCoordDeriv F (Function.update z i s) j) =ᶠ[𝓝 (z i)]
      (fun s => fderiv ℝ F (Function.update z i s) (Pi.single j 1)) := by
    filter_upwards [hlocal] with s hs
    exact coord_eq_fderiv F _ j (hs.differentiableAt (by norm_num))
  simpa only [spatialCoordDeriv, map_zero, add_zero] using
    (heval.congr_of_eventuallyEq he).deriv

theorem mixed_commute (F : SpatialPoint → ℝ) (z : SpatialPoint) (i j : Fin 3)
    (hF : ContDiffAt ℝ 2 F z) :
    spatialCoordDeriv (fun q => spatialCoordDeriv F q j) z i =
      spatialCoordDeriv (fun q => spatialCoordDeriv F q i) z j := by
  rw [mixed_eq F z i j hF, mixed_eq F z j i hF]
  exact (hF.isSymmSndFDerivAt (by norm_num)).eq _ _

theorem field_mixed_commute (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) (c : Slot) (i j : Fin 3) :
    spatialCoordDeriv (fun q => spatialCoordDeriv (fun r => f r c) q j) z i =
      spatialCoordDeriv (fun q => spatialCoordDeriv (fun r => f r c) q i) z j := by
  have ho : IsOpen spatialH := isOpen_lt continuous_const (continuous_apply 2)
  have hc := ((contDiffOn_piLp 2).mp hf c).contDiffAt (ho.mem_nhds hz)
  exact mixed_commute _ z i j (hc.of_le (WithTop.coe_le_coe.mpr le_top))

end KerRealTypeIDerivatives858
