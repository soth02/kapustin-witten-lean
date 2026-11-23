import KWL0EstRep307
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

set_option autoImplicit false

open MeasureTheory

namespace KWL0RegT1

open KWL0EstRep (Sp)

/-- The literal REP coordinate direction, with unit coefficient. -/
noncomputable def e (k : Fin 3) : Sp := EuclideanSpace.single k (1 : ℝ)

/-- Product integrability is established before using totalized Bochner integrals. -/
theorem first_product_integrable (f g : Sp → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfc : HasCompactSupport f)
    (k l : Fin 3) :
    Integrable (fun y => fderiv ℝ f y (e k) * fderiv ℝ g y (e l)) := by
  have hdf : Continuous (fun y => fderiv ℝ f y (e k)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdg : Continuous (fun y => fderiv ℝ g y (e l)) :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact (hdf.mul hdg).integrable_of_hasCompactSupport
    ((hfc.fderiv_apply ℝ (e k)).mul_right)

/-- Moving one derivative introduces precisely one minus sign. -/
theorem first_product_eq_neg_second (f g : Sp → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfc : HasCompactSupport f)
    (k l : Fin 3) :
    (∫ y, fderiv ℝ f y (e k) * fderiv ℝ g y (e l)) =
      -(∫ y, f y * fderiv ℝ (fun z => fderiv ℝ g z (e l)) y (e k)) := by
  have hG : ContDiff ℝ 1 (fun z => fderiv ℝ g z (e l)) :=
    (hg.fderiv_right (m := 1) one_add_one_eq_two.le).clm_apply contDiff_const
  have hG' : Continuous (fun y =>
      fderiv ℝ (fun z => fderiv ℝ g z (e l)) y (e k)) :=
    (hG.continuous_fderiv le_rfl).clm_apply continuous_const
  have hsecond : Integrable (fun y =>
      f y * fderiv ℝ (fun z => fderiv ℝ g z (e l)) y (e k)) :=
    (hf.continuous.mul hG').integrable_of_hasCompactSupport hfc.mul_right
  have hbase : Integrable (fun y => f y * fderiv ℝ g y (e l)) :=
    (hf.continuous.mul hG.continuous).integrable_of_hasCompactSupport hfc.mul_right
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (first_product_integrable f g hf hg hfc k l) hsecond hbase
    (hf.differentiable (by norm_num)) (hG.differentiable le_rfl)
  exact neg_eq_iff_eq_neg.mp hIBP.symm

/-- Exact frozen scalar swap: only the first scalar needs compact support. -/
theorem swap_scalar (f g : Sp → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (k l : Fin 3) :
    (∫ y, fderiv ℝ f y (e k) * fderiv ℝ g y (e l)) =
      ∫ y, fderiv ℝ f y (e l) * fderiv ℝ g y (e k) := by
  rw [first_product_eq_neg_second f g hf hg hfc k l,
    first_product_eq_neg_second f g hf hg hfc l k]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y =>
    congrArg (fun t : ℝ => f y * t) (KWL0EstRep.pd2_symm g hg y k l)

end KWL0RegT1
