import Geometry164J
set_option autoImplicit false
open scoped Topology
open Filter Set
namespace KWS3Flat164
open KWTargetApproximation KWTargetBoundary KWEnergyStepC3AK083N361

theorem modulus_eq (d : Data) (j : Fin 2) (z : ℂ) :
    boundaryModulus d (boundaryEmbed z) =
      ‖z - (KWTargetApproximation.center d j : ℂ)‖ *
      ‖z + (KWTargetApproximation.center d j : ℂ)‖ := by
  have he : KWComplexRootPotential.polynomial (roots d) z.re z.im =
      (z-(KWTargetApproximation.center d j:ℂ)) *
      (z+(KWTargetApproximation.center d j:ℂ)) := by
    have hz : (z.re:ℂ) + Complex.I * (z.im:ℂ) = z := by
      apply Complex.ext <;> simp
    simp only [KWComplexRootPotential.polynomial, roots, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, KWComplexRootPotential.factor,
      sub_zero, Complex.ofReal_sub]
    unfold KWTargetApproximation.center
    split <;> push_cast <;> calc
      _ = (((z.re:ℂ)+Complex.I*(z.im:ℂ))-(d.a:ℂ)) *
          (((z.re:ℂ)+Complex.I*(z.im:ℂ))+(d.a:ℂ)) := by ring
      _ = _ := by rw [hz] <;> ring
  unfold boundaryModulus Pr KWTargetApproximation.Pi
  simp only [KWScalarCoordinateBridge.polyRe, KWScalarCoordinateBridge.polyIm,
    extendPoint, boundaryEmbed, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  change Real.sqrt ((KWComplexRootPotential.polynomial (roots d) z.re z.im).re ^ 2 +
    (KWComplexRootPotential.polynomial (roots d) z.re z.im).im ^ 2) = _
  simp only [pow_two]
  rw [← Complex.normSq_apply, ← Complex.norm_def, he, norm_mul]

theorem lift_eq (d : Data) (q : KWCoordinateLaplacian.Point) :
    U d (extendPoint (boundaryEmbed (zc q)) q.2.2) = d.scalar q := by
  change d.scalar ((boundaryEmbed (zc q)) 1,(boundaryEmbed (zc q)) 2,q.2.2) = _
  congr 1

theorem disk_ordinary (d : Data) (ha : 0 < d.a) (j : Fin 2)
    (z : ℂ) (hz : 0 < ‖z-(KWTargetApproximation.center d j:ℂ)‖)
    (hza : ‖z-(KWTargetApproximation.center d j:ℂ)‖ ≤ d.a) :
    disk z (‖z-(KWTargetApproximation.center d j:ℂ)‖ / 2) ⊆ ordinaryBoundary d := by
  rintro b ⟨v,hv,rfl⟩
  have hh := disk_avoids d.a ha _ (KWF405Model150.center_sq d j) z hz hza v hv
  change 0 < boundaryModulus d (boundaryEmbed v)
  rw [modulus_eq d j]
  exact mul_pos (norm_pos_iff.mpr hh.1) (norm_pos_iff.mpr hh.2)

theorem s3_uniform (d : Data) (ha : 0 < d.a) (h3 : KWMinimumTarget.S3 d)
    (j : Fin 2) (z : ℂ) (hz : 0 < ‖z-(KWTargetApproximation.center d j:ℂ)‖)
    (hza : ‖z-(KWTargetApproximation.center d j:ℂ)‖ ≤ d.a) (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ v ∈ Metric.closedBall z
      (‖z-(KWTargetApproximation.center d j:ℂ)‖ / 2),
      |U d (extendPoint (boundaryEmbed v) y) -
        Real.log (y * boundaryModulus d (boundaryEmbed v))| < eps := by
  have hh := (Metric.tendstoUniformlyOn_iff.mp
    (h3 _ (disk_compact _ _) (disk_ordinary d ha j z hz hza))) eps heps
  filter_upwards [hh] with y hy v hv
  have ht := hy (boundaryEmbed v) ⟨v,hv,rfl⟩
  simpa only [Real.dist_eq, zero_sub, abs_neg] using ht

end KWS3Flat164
