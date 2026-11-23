import Seams663
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace Ball663
open Inner650
lemma grad_coord (f : E → ℝ) (y : E) (i : Fin 3) :
    grad f y i = fderiv ℝ f y (axis i) := by
  have h := inner_grad f y (axis i)
  simpa [axis] using h
lemma translated_gamma_deriv {x y : E} (hy : y ≠ x) :
    fderiv ℝ (fun z => gamma (z-x)) y = fderiv ℝ gamma (y-x) := by
  have hg := (gamma_hasFDerivAt (sub_ne_zero.2 hy)).comp y ((hasFDerivAt_id y).sub_const x)
  simp only [Function.comp_def, id_eq] at hg
  rw [hg.fderiv, (gamma_hasFDerivAt (sub_ne_zero.2 hy)).fderiv]
  ext v
  simp
lemma green_coord (f : E → ℝ) (x y : E) (i : Fin 3) :
    literalGreenField f x y i =
      f y * fderiv ℝ gamma (y-x) (axis i) - gamma (y-x) * fderiv ℝ f y (axis i) := by
  simp [literalGreenField, PiLp.sub_apply, PiLp.smul_apply, grad_coord, smul_eq_mul]
lemma derivative_eval {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (i : Fin 3) :
    fderiv ℝ (fun z => fderiv ℝ f z (axis i)) y (axis i) =
      fderiv ℝ (fderiv ℝ f) y (axis i) (axis i) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt le_rfl
  rw [fderiv_clm_apply hd (differentiableAt_const (axis i))]
  simp
theorem divA_eq {f : E → ℝ} {x y : E} (hf : ContDiffAt ℝ 2 f y) (hy : y ≠ x) :
    Cutoff658.divA f x y = -gamma (y-x) * KWP7Ball459.lap f y := by
  have hw := sub_ne_zero.2 hy
  have hdf : DifferentiableAt ℝ f y := hf.differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ gamma (y-x) := (gamma_hasFDerivAt hw).differentiableAt
  have htrans : HasFDerivAt (fun z : E => z-x) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const x
  have hdgt : DifferentiableAt ℝ (fun z => gamma (z-x)) y :=
    hdg.comp (f := fun z : E => z-x) y htrans.differentiableAt
  have hcomp (i : Fin 3) :
      fderiv ℝ (fun z => fderiv ℝ gamma (z-x) (axis i)) y (axis i) =
        fderiv ℝ (fun z => fderiv ℝ gamma z (axis i)) (y-x) (axis i) := by
    have hi : DifferentiableAt ℝ (fun z => fderiv ℝ gamma z (axis i)) (y-x) :=
      (((gamma_contDiffAt hw).fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply
        contDiffAt_const).differentiableAt le_rfl
    have hh := hi.hasFDerivAt.comp y htrans
    simp only [Function.comp_def] at hh
    rw [hh.fderiv]
    simp
  have hrow (i : Fin 3) :
      fderiv ℝ (fun z => literalGreenField f x z i) y (axis i) =
        f y * fderiv ℝ (fun z => fderiv ℝ gamma z (axis i)) (y-x) (axis i) -
          gamma (y-x) * fderiv ℝ (fderiv ℝ f) y (axis i) (axis i) := by
    have hbase : DifferentiableAt ℝ (fun z => fderiv ℝ gamma z (axis i)) (y-x) :=
      (((gamma_contDiffAt hw).fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply
        contDiffAt_const).differentiableAt le_rfl
    have hgi : DifferentiableAt ℝ (fun z => fderiv ℝ gamma (z-x) (axis i)) y :=
      hbase.comp (f := fun z : E => z-x) y htrans.differentiableAt
    have hfi : DifferentiableAt ℝ (fun z => fderiv ℝ f z (axis i)) y :=
      ((hf.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply
        contDiffAt_const).differentiableAt le_rfl
    simp_rw [green_coord]
    rw [fderiv_sub (hdf.mul hgi) (hdgt.mul hfi), fderiv_mul hdf hgi, fderiv_mul hdgt hfi]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [translated_gamma_deriv hy, hcomp i, derivative_eval hf i]
    ring
  unfold Cutoff658.divA
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, gamma_trace hw]
  simp only [mul_zero, zero_sub, neg_mul, KWP7Ball459.lap, axis, KWP7Ball459.axis]
theorem flux_integrand_eq {f : E → ℝ} {x y : E} (hy : y ≠ x) :
    (inner (literalGreenField f x y) y : ℝ) =
      f y * fderiv ℝ (fun z => gamma (z-x)) y y - gamma (y-x) * fderiv ℝ f y y := by
  rw [translated_gamma_deriv hy]
  simp only [literalGreenField, inner_sub_left, real_inner_smul_left]
  have h1 : (inner (grad gamma (y-x)) y : ℝ) = fderiv ℝ gamma (y-x) y :=
    (real_inner_comm _ _).trans (inner_grad gamma (y-x) y)
  have h2 : (inner (grad f y) y : ℝ) = fderiv ℝ f y y :=
    (real_inner_comm _ _).trans (inner_grad f y y)
  rw [h1, h2]
end Ball663
