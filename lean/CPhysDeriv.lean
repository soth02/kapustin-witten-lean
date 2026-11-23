import CPhysPolar
import CSliceJets

/-! # Gate B — actual radial and tangential derivatives

The radial derivative is *defined* as the honest derivative of the transported
function, and the angular derivative as the differential of the **actual ambient
extension** applied to a projected tangent direction.  The coordinate displays are
then proved, not supplied.

The three projected directions `P ω e₀, P ω e₁, P ω e₂` span the two-dimensional
tangent plane and are therefore a **redundant frame**, not an orthonormal basis of
it.  The Pythagoras identity below nevertheless holds exactly, because the sum of
squared components of `P ω g` over the *ambient* orthonormal basis is `‖P ω g‖²`.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace KWPhysDeriv

open MeasureTheory Measure Set Metric Finset
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWCSliceJets
open scoped ContDiff

variable {f : SpatialPoint → ℝ}

/-! ## B.0 — the differential in coordinates -/

/-- The total differential of a smooth physical scalar is the coordinate sum of its
literal `spatialCoordDeriv` partials.  This is the only place the abstract
derivative meets the existing coordinate derivative. -/
theorem fderiv_eq_sum (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (z v : SpatialPoint) :
    fderiv ℝ f z v = ∑ i : Fin 3, v i * spatialCoordDeriv f z i := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hbasis : ∀ i : Fin 3, fderiv ℝ f z (spatialCoordinateVector i)
      = spatialCoordDeriv f z i := by
    intro i
    exact congrFun (spatial_coord_eq_fderiv f hf i) z ▸ rfl
  have hv : v = ∑ i : Fin 3, v i • spatialCoordinateVector i := by
    funext j
    simp [spatialCoordinateVector, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq']
  conv_lhs => rw [hv]
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, hbasis i, smul_eq_mul]

/-! ## B.1 — the projected tangent frame -/

/-- `P ω x = x − ⟨ω,x⟩ ω`, written with an explicit coordinate sum. -/
def projTangent (u : sphere (0 : E3) 1) (x : E3) : E3 :=
  x - (∑ i : Fin 3, (u : E3) i * x i) • (u : E3)

theorem sphere_sq_sum (u : sphere (0 : E3) 1) : ∑ i : Fin 3, ((u : E3) i) ^ 2 = 1 := by
  have h : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have h2 : ‖(u : E3)‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2

@[simp] theorem projTangent_single_apply (u : sphere (0 : E3) 1) (j i : Fin 3) :
    projTangent u (EuclideanSpace.single j 1) i
      = (if i = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) i := by
  have hs : ∑ k : Fin 3, (u : E3) k * (EuclideanSpace.single j (1:ℝ)) k = (u : E3) j := by
    simp [EuclideanSpace.single_apply, Finset.sum_ite_eq', mul_comm]
  simp [projTangent, hs, EuclideanSpace.single_apply, eq_comm]

/-! ## B.2 — the two derivatives, defined as the actual analytic objects -/

/-- The radial derivative: the honest derivative of the transported function. -/
def radialDeriv (f : SpatialPoint → ℝ) (u : sphere (0 : E3) 1) (r : ℝ) : ℝ :=
  deriv (fun s : ℝ => f (polarR s u)) r

/-- The angular derivative along the `j`-th projected direction: the differential of
the **actual ambient extension** at `r·ω`, applied to `r · P ω e_j`. -/
def angularDeriv (f : SpatialPoint → ℝ) (u : sphere (0 : E3) 1) (r : ℝ) (j : Fin 3) : ℝ :=
  fderiv ℝ f (polarR r u) (coords (r • projTangent u (EuclideanSpace.single j 1)))

theorem polarR_smul_apply (r : ℝ) (u : sphere (0 : E3) 1) (i : Fin 3) :
    polarR r u i = r * (u : E3) i := rfl

/-- **B.2 (a) — the radial display.**  `∂r w = Df(rω)[ω]`. -/
theorem radialDeriv_eq (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (u : sphere (0 : E3) 1) (r : ℝ) :
    radialDeriv f u r = ∑ i : Fin 3, (u : E3) i * spatialCoordDeriv f (polarR r u) i := by
  -- `s ↦ polarR s u` is literally the linear ray `s ↦ s • coords u`.
  have hfun : (fun s : ℝ => polarR s u) = fun s : ℝ => s • coords ((u : E3)) := by
    funext s; funext i; rfl
  have hline : HasDerivAt (fun s : ℝ => polarR s u) (coords ((u : E3))) r := by
    rw [hfun]
    simpa using (hasDerivAt_id r).smul_const (coords ((u : E3)))
  have hcomp : HasDerivAt (fun s : ℝ => f (polarR s u))
      (fderiv ℝ f (polarR r u) (coords ((u : E3)))) r :=
    ((hf.differentiable (by simp) (polarR r u)).hasFDerivAt).comp_hasDerivAt r hline
  rw [radialDeriv, hcomp.deriv, fderiv_eq_sum hf]
  rfl

/-- **B.2 (b) — the angular display.**  `DΩ w[e_j] = r · Df(rω)[P ω e_j]`. -/
theorem angularDeriv_eq (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (u : sphere (0 : E3) 1)
    (r : ℝ) (j : Fin 3) :
    angularDeriv f u r j
      = r * (spatialCoordDeriv f (polarR r u) j
          - (u : E3) j * ∑ i : Fin 3, (u : E3) i * spatialCoordDeriv f (polarR r u) i) := by
  rw [angularDeriv, fderiv_eq_sum hf]
  have hco : ∀ i : Fin 3,
      coords (r • projTangent u (EuclideanSpace.single j 1)) i
        = r * ((if i = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) i) := by
    intro i
    rw [coords_smul, projTangent_single_apply]
  simp only [hco]
  have key : ∀ i : Fin 3,
      (r * ((if i = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) i))
          * spatialCoordDeriv f (polarR r u) i
        = (if i = j then r * spatialCoordDeriv f (polarR r u) i else 0)
          - r * (u : E3) j * ((u : E3) i * spatialCoordDeriv f (polarR r u) i) := by
    intro i
    by_cases h : i = j
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => key i),
    Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ j (fun i => r * spatialCoordDeriv f (polarR r u) i),
    if_pos (Finset.mem_univ j), ← Finset.mul_sum]
  ring

/-! ## B.3 — the Pythagoras identity on the redundant projected frame -/

/-- The finite projection algebra, isolated: this is the whole content of the
Pythagoras step, and it needs the unit constraint and nothing else. -/
theorem sum_sq_split (r w0 w1 w2 a0 a1 a2 : ℝ) (h : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 = 1) :
    r ^ 2 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2)
      = r ^ 2 * (w0 * a0 + w1 * a1 + w2 * a2) ^ 2
        + ((r * (a0 - w0 * (w0 * a0 + w1 * a1 + w2 * a2))) ^ 2
          + (r * (a1 - w1 * (w0 * a0 + w1 * a1 + w2 * a2))) ^ 2
          + (r * (a2 - w2 * (w0 * a0 + w1 * a1 + w2 * a2))) ^ 2) := by
  linear_combination (-(r ^ 2 * (w0 * a0 + w1 * a1 + w2 * a2) ^ 2)) * h

/-- **B.3.**  `r² Σ_j |∂_j f(rω)|² = r² |∂r w|² + Σ_j |DΩ w[e_j]|²`.

Proved from the finite projection algebra and `Σ ω_i² = 1`; the redundancy of the
three projected directions is exactly what makes the second sum `r²‖P ω g‖²`. -/
theorem radial_tangential_pythagoras (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (u : sphere (0 : E3) 1) (r : ℝ) :
    r ^ 2 * ∑ j : Fin 3, (spatialCoordDeriv f (polarR r u) j) ^ 2
      = r ^ 2 * (radialDeriv f u r) ^ 2 + ∑ j : Fin 3, (angularDeriv f u r j) ^ 2 := by
  have hrad := radialDeriv_eq hf u r
  have hang := fun j => angularDeriv_eq hf u r j
  have hunit : ((u : E3) 0) ^ 2 + ((u : E3) 1) ^ 2 + ((u : E3) 2) ^ 2 = 1 := by
    simpa [Fin.sum_univ_three] using sphere_sq_sum u
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hrad, hang 0, hang 1, hang 2,
    Fin.sum_univ_three]
  exact sum_sq_split r _ _ _ _ _ _ hunit

/-! ## B.4 — the height Hardy term keeps its equatorial singularity -/

/-- **B.4.**  `r² |f(rω)/(rω₂)|² = |w(r,ω)/ω₂|²`.  The height denominator is
preserved: replacing `y` by the radius would discard the equatorial singularity. -/
theorem hardy_height (f : SpatialPoint → ℝ) (u : sphere (0 : E3) 1) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * (f (polarR r u) / (polarR r u) 2) ^ 2
      = (f (polarR r u) / (u : E3) 2) ^ 2 := by
  rw [polarR_smul_apply]
  rcases eq_or_ne ((u : E3) 2) 0 with h0 | h0
  · simp [h0]
  · field_simp
    ring

end KWPhysDeriv
