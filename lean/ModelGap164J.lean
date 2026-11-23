import Factors164J
set_option autoImplicit false
open scoped Topology
open Filter Set
namespace KWS3Flat164
open KWCoordinateLaplacian KWTargetApproximation KWTargetBoundary KWEnergyStepC3AK083N361

theorem radius_flat (p : ℝ) (xi : Point) (hy : xi.2.2 = 0) :
    Rp p xi = ‖zc xi - (p:ℂ)‖ := by
  unfold Rp zeta zc
  rw [hy]
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, Complex.norm_def]
  congr 2
  apply Complex.ext <;> simp

theorem continuous_zc : Continuous (zc : Point → ℂ) := by
  have he : (zc : Point → ℂ) = fun q => (q.1:ℂ) + (q.2.1:ℂ)*Complex.I := by
    funext q
    apply Complex.ext <;> simp [zc]
  rw [he]
  fun_prop

theorem continuous_radius (p : ℝ) : Continuous (Rp p) := by
  unfold Rp zeta
  simp only [Complex.normSq_apply]
  fun_prop

theorem source_gap (d : Data) (j : Fin 2) (q : Point) (hy : 0 < q.2.2)
    (hn : zc q - (KWTargetApproximation.center d j:ℂ) ≠ 0)
    (hp : zc q + (KWTargetApproximation.center d j:ℂ) ≠ 0) :
    d.scalar q - KWF405Model150.m d j q =
      (U d (extendPoint (boundaryEmbed (zc q)) q.2.2) -
        Real.log (q.2.2 * boundaryModulus d (boundaryEmbed (zc q)))) +
      (Real.log ‖zc q-(KWTargetApproximation.center d j:ℂ)‖ -
        Real.log (Rp (KWTargetApproximation.center d j) q)) := by
  rw [lift_eq, modulus_eq d j]
  unfold KWF405Model150.m
  rw [Real.log_mul (ne_of_gt hy) (ne_of_gt (mul_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hp))),
    Real.log_mul (ne_of_gt (norm_pos_iff.mpr hn)) (ne_of_gt (norm_pos_iff.mpr hp)),
    Real.log_mul (ne_of_gt hy) (ne_of_gt (KWF405Model150.radius_pos _ _ hy))]
  ring

theorem model_gap_limit (p : ℝ) (xi : Point) (hy : xi.2.2 = 0) (hr : 0 < Rp p xi) :
    Tendsto (fun q : Point => Real.log ‖zc q-(p:ℂ)‖ - Real.log (Rp p q)) (𝓝 xi) (𝓝 0) := by
  have hflat := radius_flat p xi hy
  have hz : 0 < ‖zc xi-(p:ℂ)‖ := hflat ▸ hr
  have hc : ContinuousAt (fun q : Point => Real.log ‖zc q-(p:ℂ)‖ - Real.log (Rp p q)) xi :=
    (((continuous_zc.sub continuous_const).norm.continuousAt).log (ne_of_gt hz)).sub
      ((continuous_radius p).continuousAt.log (ne_of_gt hr))
  simpa only [hflat, sub_self] using hc.tendsto

/-- The model-only epsilon bound has no unknown scalar field and no S3 premise. -/
theorem model_gap_small (p : ℝ) (xi : Point) (hy : xi.2.2 = 0) (hr : 0 < Rp p xi)
    (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ q in 𝓝 xi, |Real.log ‖zc q-(p:ℂ)‖ - Real.log (Rp p q)| < eps := by
  simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp (model_gap_limit p xi hy hr) eps heps

end KWS3Flat164
