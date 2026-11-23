import Transfer474
set_option autoImplicit false
noncomputable section
namespace KWP6Knot478
open KWCoordinateLaplacian KWEnergyStepC3AK083N361 KWEnergyStepC3PtDiff402

theorem potential_two_roots (d : KWTargetApproximation.Data) (q : Point) :
    KWPolynomialKWReconstruction.potential (KWTargetApproximation.roots d) q =
      ((q.1-d.a)^2+q.2.1^2) * ((q.1+d.a)^2+q.2.1^2) := by
  simp [KWPolynomialKWReconstruction.potential, KWPhysicalJetGeometry.planarPotential,
    KWTargetApproximation.roots, Fin.prod_univ_two, sub_neg_eq_add]

theorem potential_centered (d : KWTargetApproximation.Data) (j : Fin 2) (q : Point) :
    KWPolynomialKWReconstruction.potential (KWTargetApproximation.roots d) q =
      ‖zeta (KWTargetApproximation.center d j) q‖^2 *
      ‖zc q + (KWTargetApproximation.center d j : ℂ)‖^2 := by
  rw [potential_two_roots]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, zeta, zc,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  unfold KWTargetApproximation.center
  split_ifs <;> ring

-- The same point and coordinate slices on both sides; no operator renaming.
theorem laplacian_hKnot_sub (d : KWTargetApproximation.Data) (j : Fin 2) (q : Point)
    (hu : SliceRegular d.scalar q)
    (hm : SliceRegular (fun x => Real.log
      (2*d.a*x.2.2*Rp (KWTargetApproximation.center d j) x)) q) :
    laplacian (hKnot d j) q = laplacian d.scalar q -
      laplacian (fun x => Real.log (2*d.a*x.2.2*Rp (KWTargetApproximation.center d j) x)) q :=
  laplacian_sub hu hm

theorem s1_at (d : KWTargetApproximation.Data) (h1 : KWMinimumTarget.S1 d)
    (q : Point) (hy : 0 < q.2.2) :
    laplacian d.scalar q = -KWPolynomialKWReconstruction.potential
      (KWTargetApproximation.roots d) q * Real.exp (-2*d.scalar q) := by
  have hh := h1 q hy
  unfold scalarResidual at hh
  linarith

theorem hKnot_xSlice (d : KWTargetApproximation.Data) (j : Fin 2) (q : Point) :
    xSlice (hKnot d j) q = fun t => xSlice d.scalar q t -
      xSlice (fun x => Real.log (2*d.a*x.2.2*Rp (KWTargetApproximation.center d j) x)) q t := rfl

end KWP6Knot478
