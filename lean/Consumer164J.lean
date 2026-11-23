import Joint164J
set_option autoImplicit false
open scoped Topology
open Filter Set
namespace KWS3Flat164
open KWCoordinateLaplacian KWTargetApproximation KWEnergyStepC3AK083N361

theorem radius_coords (p : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Rp p (KWIdent482.coords x) = ‖x - KWNamed454.vec (p,0,0)‖ := by
  rw [KWNamed454.radius_eq_enorm, KWNamed454.enorm_eq_norm]
  congr 1
  ext i
  fin_cases i <;> simp [KWNamed454.vec, KWIdent482.coords]

/-- Literal Euclidean C3-FLAT application, including the rim. -/
theorem c3_flat (d : Data) (hd : ValidData d) (h3 : KWMinimumTarget.S3 d)
    (j : Fin 2) (xi : EuclideanSpace ℝ (Fin 3)) (hy : xi 2 = 0)
    (hr : 0 < ‖xi - KWNamed454.vec (KWTargetApproximation.center d j,0,0)‖)
    (hra : ‖xi - KWNamed454.vec (KWTargetApproximation.center d j,0,0)‖ ≤ d.a) :
    Tendsto (fun q => d.scalar (KWIdent482.coords q) - KWF405Model150.m d j (KWIdent482.coords q))
      (𝓝[{q : EuclideanSpace ℝ (Fin 3) | 0 < q 2 ∧
        ‖q - KWNamed454.vec (KWTargetApproximation.center d j,0,0)‖ < d.a}] xi) (𝓝 0) := by
  have hh := euclidean_limit d hd h3 j xi
    (by simpa [KWIdent482.coords] using hy)
    (by simpa only [radius_coords] using hr)
    (by simpa only [radius_coords] using hra)
  simp only [radius_coords] at hh
  exact hh

end KWS3Flat164
