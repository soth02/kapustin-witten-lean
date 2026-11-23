import KerRealSubharmonicCalculus1153
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealSubharmonicCalculus1153
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWTargetApproximation KerRealOddFourCurrent902 KerRealDefectVerticalConstancy1014
open Filter
open scoped ContDiff ENNReal Topology

theorem second_line1153 (F : SpatialPoint → ℝ) (hF : Smooth F)
    (i : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH) :
    deriv (deriv (fun t => F (Function.update z i t))) (z i) = D i (D i F) z := by
  have hl : ∀ᶠ t in 𝓝 (z i), Function.update z i t ∈ spatialH := by
    have ht : Filter.Tendsto (Function.update z i) (𝓝 (z i)) (𝓝 z) := by
      simpa only [ContinuousAt, Function.update_eq_self] using (hasDerivAt_update z i (z i)).continuousAt
    exact ht.eventually (spatialH_open.mem_nhds hz)
  have he : deriv (fun t => F (Function.update z i t)) =ᶠ[𝓝 (z i)]
      (fun t => D i F (Function.update z i t)) := by
    filter_upwards [hl] with t ht
    have hd := coord_hasDeriv F hF (Function.update z i t) ht i
    simp only [Function.update_idem, Function.update_same] at hd
    exact hd.deriv.trans (D_eq F hF _ ht i).symm
  rw [he.deriv_eq]
  exact (coord_hasDeriv (D i F) (D_smooth F hF i) z hz i).deriv.trans
    (D_eq (D i F) (D_smooth F hF i) z hz i).symm

theorem vector_eta1153 (z : SpatialPoint) : (![z 0,z 1,z 2] : SpatialPoint) = z := by
  ext i; fin_cases i <;> rfl

theorem laplacian_D1153 (F : SpatialPoint → ℝ) (hF : Smooth F)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    KWCoordinateLaplacian.laplacian (fun p => F ![p.1,p.2.1,p.2.2]) (z 0,z 1,z 2) =
      D 0 (D 0 F) z + D 1 (D 1 F) z + D 2 (D 2 F) z := by
  have ex : (fun t => F ![t,z 1,z 2]) = (fun t => F (Function.update z 0 t)) := by
    funext t; congr 1; ext i; fin_cases i <;> rfl
  have ew : (fun t => F ![z 0,t,z 2]) = (fun t => F (Function.update z 1 t)) := by
    funext t; congr 1; ext i; fin_cases i <;> rfl
  have ey : (fun t => F ![z 0,z 1,t]) = (fun t => F (Function.update z 2 t)) := by
    funext t; congr 1; ext i; fin_cases i <;> rfl
  change deriv (deriv (fun t => F ![t,z 1,z 2])) (z 0) +
    deriv (deriv (fun t => F ![z 0,t,z 2])) (z 1) +
    deriv (deriv (fun t => F ![z 0,z 1,t])) (z 2) = _
  rw [ex, ew, ey, second_line1153 F hF 0 z hz,
    second_line1153 F hF 1 z hz, second_line1153 F hF 2 z hz]

theorem D_square1153 (F : SpatialPoint → ℝ) (hF : Smooth F)
    (i : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH) :
    D i (fun p => F p ^ 2) z = D i F z * F z + F z * D i F z := by
  simpa only [pow_two] using D_mul F F hF hF i z hz

theorem second_square1153 (F : SpatialPoint → ℝ) (hF : Smooth F)
    (i : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH) :
    D i (D i (fun p => F p ^ 2)) z = 2 * (F z * D i (D i F) z + (D i F z)^2) := by
  rw [D_congr _ _ (fun p hp => D_square1153 F hF i p hp) i z hz]
  rw [D_add _ _ ((D_smooth F hF i).mul hF) (hF.mul (D_smooth F hF i)) i z hz,
    D_mul _ _ (D_smooth F hF i) hF i z hz,
    D_mul _ _ hF (D_smooth F hF i) i z hz]
  ring

theorem second_sum_squares1153 (F G : SpatialPoint → ℝ) (hF : Smooth F) (hG : Smooth G)
    (i : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH) :
    D i (D i (fun p => F p^2 + G p^2)) z =
      2 * (F z * D i (D i F) z + G z * D i (D i G) z + (D i F z)^2 + (D i G z)^2) := by
  rw [D_congr _ _ (fun p hp => D_add _ _ (hF.pow 2) (hG.pow 2) i p hp) i z hz,
    D_add _ _ (D_smooth _ (hF.pow 2) i) (D_smooth _ (hG.pow 2) i) i z hz,
    second_square1153 F hF i z hz, second_square1153 G hG i z hz]
  ring

end KerRealSubharmonicCalculus1153
