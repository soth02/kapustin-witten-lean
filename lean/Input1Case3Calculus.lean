import Input1Case3Rows
set_option autoImplicit false
noncomputable section
open Filter KWKerRealSourceBindCore717 Input1Case3Rows Input1Case2Calculus
open scoped ContDiff Topology
namespace Input1Case3Calculus

theorem D_add (j : Fin 3) {f g : Space → ℂ} {q : Space}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    D j (fun x => f x + g x) q = D j f q + D j g q := by
  unfold D; rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]; rfl
theorem D_cmul (j : Fin 3) (a : ℂ) {f : Space → ℂ} {q : Space} (hf : DifferentiableAt ℝ f q) :
    D j (fun x => a * f x) q = a * D j f q := by
  unfold D; rw [(hf.hasFDerivAt.const_mul a).fderiv]; rfl

theorem cov_germ (j : Fin 3) {f g : Space → ℂ} {q : Space} (h : f =ᶠ[𝓝 q] g) :
    cov j f q = cov j g q := by rw [cov,cov,D_germ j h,h.eq_of_nhds]
theorem cov_cmul (j : Fin 3) (a : ℂ) {f : Space → ℂ} {q : Space} (hf : DifferentiableAt ℝ f q) :
    cov j (fun x => a * f x) q = a * cov j f q := by rw [cov,cov,D_cmul _ _ hf]; ring

theorem dpart {u : Space → ℂ} {q : Space} (hu : ContDiffAt ℝ ∞ u q) (j : Fin 3) :
    DifferentiableAt ℝ (D j u) q :=
  ((hu.fderiv_right (by simp) : ContDiffAt ℝ ∞ (fderiv ℝ u) q).clm_apply contDiffAt_const).differentiableAt (by simp)
private theorem mixed {u : Space → ℂ} {q : Space} (hu : ContDiffAt ℝ ∞ u q) (j k : Fin 3) :
    D j (D k u) q = D k (D j u) q := by
  have hd := (hu.fderiv_right (by simp) : ContDiffAt ℝ ∞ (fderiv ℝ u) q).differentiableAt (by simp)
  have eq_partial (i m : Fin 3) : D i (D m u) q = fderiv ℝ (fderiv ℝ u) q (sigma i) (sigma m) := by
    unfold D
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const (sigma m) q)).fderiv]
    simp
  rw [eq_partial,eq_partial]
  exact (hu.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq _ _

theorem cov_diff {u : Space → ℂ} {q : Space} (hu : ContDiffAt ℝ ∞ u q) (j : Fin 3)
    (ha : DifferentiableAt ℝ (coeff j) q) : DifferentiableAt ℝ (cov j u) q :=
  (dpart hu j).add (ha.mul (hu.differentiableAt (by simp)))

theorem cov_comm {u : Space → ℂ} {q : Space} (hu : ContDiffAt ℝ ∞ u q)
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (coeff j) q) :
    cov 0 (cov 1 u) q - cov 1 (cov 0 u) q = (D 0 (coeff 1) q - D 1 (coeff 0) q) * u q := by
  have diff := hu.differentiableAt (by simp)
  have jet (j k : Fin 3) : cov j (cov k u) q =
      D j (D k u) q + (D j (coeff k) q * u q + coeff k q * D j u q) +
      coeff j q * (D k u q + coeff k q * u q) := by
    change D j (fun x => D k u x + coeff k x * u x) q + _ = _
    rw [D_add _ (dpart hu _) ((ha k).mul diff),D_mul _ (ha k) diff]; rfl
  rw [jet,jet,mixed hu 0 1]; ring

theorem horizontal {u : Space → ℂ} {q : Space} (hu : ContDiffAt ℝ ∞ u q)
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (coeff j) q) :
    cov 0 (covPlus u) q - Complex.I * cov 1 (covPlus u) q =
    cov 0 (cov 0 u) q + cov 1 (cov 1 u) q +
        Complex.I * (D 0 (coeff 1) q - D 1 (coeff 0) q) * u q := by
  have line (j : Fin 3) : cov j (covPlus u) q = cov j (cov 0 u) q + Complex.I * cov j (cov 1 u) q := by
    change D j (fun x => cov 0 u x + Complex.I * cov 1 u x) q + _ = _
    rw [D_add _ (cov_diff hu _ (ha 0)) ((cov_diff hu _ (ha 1)).const_mul _),D_cmul _ _ (cov_diff hu _ (ha 1))]
    simp only [covPlus,cov]; ring
  rw [line,line]
  linear_combination (norm := (ring_nf; simp [Complex.I_sq])) Complex.I * cov_comm hu ha

end Input1Case3Calculus
