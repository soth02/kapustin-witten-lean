import KerRealNewtonianTestIntegrability944
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option autoImplicit false
open scoped ContDiff
noncomputable section
namespace KerRealGreenDifferential954
abbrev Z := KerRealE1SymbolBridge924.Z
open KerRealE1SymbolBridge924 (coordDeriv)
open KerRealPuncturedKernel933 (newtonian kappa radius radiusSq)

noncomputable def greenField (phi : Z → ℝ) (p : Z) : Z :=
  fun j => KerRealPuncturedKernel933.newtonian p *
    KerRealE1SymbolBridge924.coordDeriv phi p j +
    KerRealPuncturedKernel933.kappa p j * phi p

/-- The literal update-line derivative is the line derivative of any function
that is Frechet differentiable at the base point (pointwise version of 944). -/
theorem line_hasDerivAt {g : Z → ℝ} {q : Z} (hg : DifferentiableAt ℝ g q)
    (j : Fin 3) :
    HasDerivAt (fun s => g (Function.update q j s)) (coordDeriv g q j) (q j) := by
  have hl := hg.hasFDerivAt.comp_hasDerivAt_of_eq (q j)
    (hasDerivAt_update q j (q j)) (by simp)
  exact hl.differentiableAt.hasDerivAt

theorem coordDeriv_eq_fderiv_at {g : Z → ℝ} {q : Z} (hg : DifferentiableAt ℝ g q)
    (j : Fin 3) : coordDeriv g q j = fderiv ℝ g q (Pi.single j 1) :=
  (hg.hasFDerivAt.comp_hasDerivAt_of_eq (q j)
    (hasDerivAt_update q j (q j)) (by simp)).deriv

theorem newtonian_differentiableAt {q : Z} (hq : q ≠ 0) :
    DifferentiableAt ℝ newtonian q :=
  (KerRealPuncturedKernel933.newtonian_contDiffOn.contDiffAt
    (isOpen_ne.mem_nhds hq)).differentiableAt (by simp)

theorem radius_differentiableAt {q : Z} (hq : q ≠ 0) :
    DifferentiableAt ℝ radius q :=
  (KerRealPuncturedKernel933.radiusSq_contDiff.differentiable (by simp) q).sqrt
    (ne_of_gt (KerRealPuncturedKernel933.radiusSq_pos q hq))

theorem kappa_differentiableAt {q : Z} (hq : q ≠ 0) (j : Fin 3) :
    DifferentiableAt ℝ (fun t => kappa t j) q := by
  show DifferentiableAt ℝ (fun t : Z => t j / (4 * Real.pi * (radius t)^3)) q
  have hn : DifferentiableAt ℝ (fun t : Z => t j) q := differentiableAt_apply j q
  have hd : DifferentiableAt ℝ (fun t : Z => 4 * Real.pi * (radius t)^3) q :=
    ((radius_differentiableAt hq).pow 3).const_mul (4 * Real.pi)
  simp only [div_eq_mul_inv]
  exact hn.mul <| hd.inv
    (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos))
      (pow_ne_zero 3 (ne_of_gt (KerRealPuncturedKernel933.radius_pos q hq))))

/-- Off the origin, the update-line derivative of kappa_j in direction j. -/
theorem coordDeriv_kappa_self {q : Z} (hq : q ≠ 0) (j : Fin 3) :
    coordDeriv (fun t => kappa t j) q j =
      ((radius q)^2 - 3 * (q j)^2) / (4 * Real.pi * (radius q)^5) := by
  have hr0 := KerRealPuncturedKernel933.radius_pos q hq
  have hs := KerRealPuncturedKernel933.radiusSq_update_deriv q j
  have hr := hs.sqrt (by simpa using ne_of_gt (KerRealPuncturedKernel933.radiusSq_pos q hq))
  have hden := (hr.pow 3).const_mul (4 * Real.pi)
  have hnum : HasDerivAt (fun s => Function.update q j s j) 1 (q j) := by
    simpa using hasDerivAt_id (q j)
  have hdiv := hnum.div hden (by
    simpa [radius] using mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0)
      (ne_of_gt Real.pi_pos)) (pow_ne_zero 3 (ne_of_gt hr0)))
  have h := hdiv.deriv
  simp only [Function.update_eq_self] at h
  change coordDeriv (fun t => kappa t j) q j = _ at h
  rw [h]
  change (1 * (4 * Real.pi * radius q ^ 3) -
      q j * (4 * Real.pi * (((3 : ℕ) : ℝ) * radius q ^ (3 - 1) *
        (2 * q j / (2 * radius q))))) / (4 * Real.pi * radius q ^ 3) ^ 2 = _
  field_simp [ne_of_gt hr0, ne_of_gt Real.pi_pos]
  ring

/-- The divergence of kappa vanishes off the origin. -/
theorem div_kappa_zero {q : Z} (hq : q ≠ 0) :
    (∑ j : Fin 3, coordDeriv (fun t => kappa t j) q j) = 0 := by
  have hr0 := KerRealPuncturedKernel933.radius_pos q hq
  have hsq := KerRealPuncturedKernel933.radius_sq q
  simp only [Fin.sum_univ_three, coordDeriv_kappa_self hq] at hsq ⊢
  simp only [radiusSq, Fin.sum_univ_three] at hsq
  rw [div_add_div_same, div_add_div_same, div_eq_zero_iff]
  left
  linear_combination 3 * hsq

theorem greenField_component_differentiableAt (phi : Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) {q : Z} (hq : q ≠ 0) (j : Fin 3) :
    DifferentiableAt ℝ (fun x => greenField phi x j) q := by
  show DifferentiableAt ℝ (fun x => newtonian x * coordDeriv phi x j +
    kappa x j * phi x) q
  exact ((newtonian_differentiableAt hq).mul
    ((KerRealNewtonianTestIntegrability944.contDiff_coordDeriv hphi j).differentiable
      (by simp) q)).add
    ((kappa_differentiableAt hq j).mul (hphi.differentiable (by simp) q))

/-- The j-th component's update-line derivative in direction j (product rule). -/
theorem coordDeriv_greenField_component (phi : Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) {q : Z} (hq : q ≠ 0) (j : Fin 3) :
    coordDeriv (fun x => greenField phi x j) q j =
      coordDeriv newtonian q j * coordDeriv phi q j +
        newtonian q * coordDeriv (fun p => coordDeriv phi p j) q j +
      (coordDeriv (fun t => kappa t j) q j * phi q +
        kappa q j * coordDeriv phi q j) := by
  have h1 := line_hasDerivAt (newtonian_differentiableAt hq) j
  have h2 := line_hasDerivAt
    ((KerRealNewtonianTestIntegrability944.contDiff_coordDeriv hphi j).differentiable
      (by simp) q) j
  have h3 := line_hasDerivAt (kappa_differentiableAt hq j) j
  have h4 := line_hasDerivAt (hphi.differentiable (by simp) q) j
  have h := ((h1.mul h2).add (h3.mul h4)).deriv
  simp only [Function.update_eq_self] at h
  exact h

theorem green_differential
    (phi : Z → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (q : Z) (hq : q ≠ 0) :
    DifferentiableAt ℝ (greenField phi) q ∧
    (∑ j : Fin 3, (fderiv ℝ (greenField phi) q) (Pi.single j 1) j) =
      KerRealPuncturedKernel933.newtonian q *
        KerRealNewtonianTestIntegrability944.scalarLaplacian phi q := by
  have hV := greenField_component_differentiableAt phi hphi hq
  refine ⟨differentiableAt_pi.2 hV, ?_⟩
  have hpi : fderiv ℝ (greenField phi) q =
      ContinuousLinearMap.pi (fun i => fderiv ℝ (fun x => greenField phi x i) q) :=
    fderiv_pi hV
  have htr : ∀ j : Fin 3, (fderiv ℝ (greenField phi) q) (Pi.single j 1) j =
      coordDeriv newtonian q j * coordDeriv phi q j +
        newtonian q * coordDeriv (fun p => coordDeriv phi p j) q j +
      (coordDeriv (fun t => kappa t j) q j * phi q +
        kappa q j * coordDeriv phi q j) := by
    intro j
    rw [hpi, ContinuousLinearMap.pi_apply, ← coordDeriv_eq_fderiv_at (hV j)]
    exact coordDeriv_greenField_component phi hphi hq j
  have hdiv := div_kappa_zero hq
  simp only [htr, KerRealPuncturedKernel933.coordDeriv_newtonian q hq,
    KerRealNewtonianTestIntegrability944.scalarLaplacian, Fin.sum_univ_three] at hdiv ⊢
  linear_combination phi q * hdiv

/-- The binder form consumed by the rectangular divergence theorem. -/
theorem green_hasFDerivAt
    (phi : Z → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (q : Z) (hq : q ≠ 0) :
    HasFDerivAt (greenField phi) (fderiv ℝ (greenField phi) q) q :=
  (green_differential phi hphi q hq).1.hasFDerivAt

end KerRealGreenDifferential954
