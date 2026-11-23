import Geometry917
set_option autoImplicit false
noncomputable section
namespace KerRealP7InteriorGradient915
open KWA3StaticSlices
open Filter Topology
open scoped BigOperators ContDiff

noncomputable def pulled (b : SpatialPoint → ℝ) (z : SpatialPoint) (r : ℝ) (x : E) : ℝ :=
  b (transport z r x) - b z

theorem transport_hasFDerivAt (z : SpatialPoint) (r : ℝ) (x : E) :
    HasFDerivAt (transport z r) (r • iota.toContinuousLinearMap) x := by
  exact (iota.toContinuousLinearMap.hasFDerivAt.const_smul r).const_add z

theorem pulled_contDiffOn {b : SpatialPoint → ℝ} {c z : SpatialPoint} {R r : ℝ}
    (hb : ContDiffOn ℝ (∞ : WithTop ℕ∞) b (ball908 c R)) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (pulled b z r)
      (transport z r ⁻¹' ball908 c R) := by
  exact (hb.comp (transport_contDiff z r).contDiffOn (fun _ hx => hx)).sub contDiffOn_const

theorem pulled_first {b : SpatialPoint → ℝ} {z : SpatialPoint} {r : ℝ} {x : E}
    (hb : DifferentiableAt ℝ b (transport z r x)) (j : Fin 3) :
    fderiv ℝ (pulled b z r) x (KWP7Ball459.axis j) =
      r * spatialCoordDeriv b (transport z r x) j := by
  have h := (hb.hasFDerivAt.comp x (transport_hasFDerivAt z r x)).sub_const (b z)
  have hf : fderiv ℝ (pulled b z r) x =
      (fderiv ℝ b (transport z r x)).comp (r • iota.toContinuousLinearMap) := h.fderiv
  rw [hf]
  simp [ContinuousLinearMap.comp_apply, iota_axis,
    spatialCoordDeriv_fderiv hb, pulled, smul_eq_mul]

theorem coord_contDiffAt {b : SpatialPoint → ℝ} {c q : SpatialPoint} {R : ℝ}
    (hb : ContDiffOn ℝ (∞ : WithTop ℕ∞) b (ball908 c R))
    (hq : q ∈ ball908 c R) (j : Fin 3) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun p => spatialCoordDeriv b p j) q := by
  have hqN := (isOpen_ball908 c R).mem_nhds hq
  have hd := (hb.contDiffAt hqN).fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)
  have hc := hd.clm_apply (contDiffAt_const (c := Pi.single j (1 : ℝ)))
  apply hc.congr_of_eventuallyEq
  filter_upwards [hqN] with p hp
  exact spatialCoordDeriv_fderiv
    ((hb.contDiffAt ((isOpen_ball908 c R).mem_nhds hp)).differentiableAt (by simp)) j

theorem pulled_second {b : SpatialPoint → ℝ} {c z : SpatialPoint} {R r : ℝ} {x : E}
    (hb : ContDiffOn ℝ (∞ : WithTop ℕ∞) b (ball908 c R))
    (hx : transport z r x ∈ ball908 c R) (i j : Fin 3) :
    fderiv ℝ (fderiv ℝ (pulled b z r)) x (KWP7Ball459.axis i) (KWP7Ball459.axis j) =
      r^2 * spatialCoordDeriv (fun q => spatialCoordDeriv b q j) (transport z r x) i := by
  let F := pulled b z r
  let g := fun q => spatialCoordDeriv b q j
  have hU := (isOpen_ball908 c R).preimage (transport_contDiff z r).continuous
  have hxN := hU.mem_nhds hx
  have hF := (pulled_contDiffOn (z := z) (r := r) hb).contDiffAt hxN
  have hdF := (hF.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g (transport z r x) :=
    (coord_contDiffAt hb hx j).differentiableAt (by simp)
  have he : (fun y => fderiv ℝ F y (KWP7Ball459.axis j)) =ᶠ[nhds x]
      (fun y => r • g (transport z r y)) := by
    filter_upwards [hxN] with y hy
    exact pulled_first
      ((hb.contDiffAt ((isOpen_ball908 c R).mem_nhds hy)).differentiableAt (by simp)) j
  have hleft := (hdF.hasFDerivAt.clm_apply (hasFDerivAt_const (KWP7Ball459.axis j) x)).fderiv
  have hright : fderiv ℝ (fun y => r • g (transport z r y)) x =
      r • (fderiv ℝ g (transport z r x)).comp (r • iota.toContinuousLinearMap) :=
    ((hg.hasFDerivAt.comp x (transport_hasFDerivAt z r x)).const_smul r).fderiv
  have he' := congrArg (fun l : E →L[ℝ] ℝ => l (KWP7Ball459.axis i)) he.fderiv_eq
  rw [hleft, hright] at he'
  simpa [F, g, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    iota_axis, spatialCoordDeriv_fderiv hg, smul_eq_mul, pow_two, mul_assoc] using he'

theorem pulled_lap {b : SpatialPoint → ℝ} {c z : SpatialPoint} {R r : ℝ} {x : E}
    (hb : ContDiffOn ℝ (∞ : WithTop ℕ∞) b (ball908 c R))
    (hx : transport z r x ∈ ball908 c R) :
    KWP7Ball459.lap (pulled b z r) x = r^2 * lap908 b (transport z r x) := by
  simp only [KWP7Ball459.lap, lap908, pulled_second hb hx, Finset.mul_sum]

theorem pulled_norm {b : SpatialPoint → ℝ} {z : SpatialPoint} {r : ℝ}
    (hr : 0 ≤ r) (hb : DifferentiableAt ℝ b z) :
    ‖fderiv ℝ (pulled b z r) 0‖ = r * Real.sqrt (gradSq908 b z) := by
  have hb' : DifferentiableAt ℝ b (transport z r 0) := by simpa [transport_zero] using hb
  rw [euclidean_dual_norm]
  simp only [pulled_first hb', transport_zero, mul_pow, ← Finset.mul_sum, gradSq908]
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

end KerRealP7InteriorGradient915
