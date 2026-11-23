import Slot2Weitzenbock066
import Slot7Weitzenbock066
import Input1StepARelT066
import Input1StepARelZ066
import Input1StepARelC45066
import Input1StepARelC7066
import Input1StepANablaXi066
import Input1StepACommutator066
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open scoped ContDiff
namespace Input1StepADecouple066

theorem slot_decoupling (psi : Space → V) (q : Space) (hq : 0 < q 2)
    (hpsi : ContDiffAt ℝ 2 psi q) (hXi : Xi2 psi =ᶠ[nhds q] 0) (j : Fin 3) :
    (∑ u : Fin 3, nablaCartesian (fun x => nablaCartesian psi x u) q u) ((2 : Fin 8), j) =
      -(∑ k : Fin 3, diagonalAd (modelHiggs q k) (diagonalAd (modelHiggs q k) (psi q))) ((2 : Fin 8), j) ∧
    (∑ u : Fin 3, nablaCartesian (fun x => nablaCartesian psi x u) q u) ((7 : Fin 8), j) =
      -(∑ k : Fin 3, diagonalAd (modelHiggs q k) (diagonalAd (modelHiggs q k) (psi q))) ((7 : Fin 8), j) := by
  have hdiff := hpsi.differentiableAt (by norm_num)
  have hD (i : Fin 3) : DifferentiableAt ℝ (fun x => nablaCartesian psi x i) q := by
    have hf := (hpsi.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
    have ha := (KWKerRealRadialClose719.connection_smooth_at hq i).differentiableAt (by simp)
    exact (hf.clm_apply (differentiableAt_const (sigma i))).add
      (Input1StepAAdProd066.diagonalAd_fderiv _ psi q (sigma i) ha hdiff).1
  have hvalue : Xi2 psi q = 0 := hXi.eq_of_nhds
  have hderiv : fderiv ℝ (Xi2 psi) q = 0 := by
    rw [hXi.fderiv_eq]
    exact (hasFDerivAt_const (0 : V) q).fderiv
  have had0 (a : Space) : diagonalAd a 0 = 0 := (Input1StepAAdProd066.adBilinear a).map_zero
  have hzero (w : Fin 3) : nablaCartesian (Xi2 psi) q w = 0 := by
    simp only [nablaCartesian, hderiv, hvalue, had0, ContinuousLinearMap.zero_apply, add_zero]
  have ht := Input1StepARelT066.relation_t q hq
  have hz := Input1StepARelZ066.relation_z q hq
  have hc := Input1StepARelC45066.relation_c45 q hq
  have r2 := Input1StepASlot2066.slot2_weitzenbock (psi q) (nablaCartesian psi q)
    (fun w u => nablaCartesian (fun x => nablaCartesian psi x u) q w)
    (modelHiggs q) (modelHiggsDeriv q) (modelCurvature q)
    (Input1StepACommutator066.nabla_comm psi q hq hpsi)
    ht.1 ht.2 hz.1 hz.2 hc.1 hc.2 (Input1StepARelC7066.relation_c7 q hq)
    0 hvalue.symm (fun _ => 0)
    (fun w => (hzero w).symm.trans (Input1StepANablaXi066.nabla_Xi2 psi q hq hdiff hD w)) j
  have r7 := Input1StepASlot7066.slot7_weitzenbock (psi q) (nablaCartesian psi q)
    (fun w u => nablaCartesian (fun x => nablaCartesian psi x u) q w)
    (modelHiggs q) (modelHiggsDeriv q) (modelCurvature q)
    (Input1StepACommutator066.nabla_comm psi q hq hpsi)
    ht.1 ht.2 hz.1 hz.2 hc.1 hc.2 (Input1StepARelC7066.relation_c7 q hq)
    0 hvalue.symm (fun _ => 0)
    (fun w => (hzero w).symm.trans (Input1StepANablaXi066.nabla_Xi2 psi q hq hdiff hD w)) j
  simp only [had0, PiLp.zero_apply, neg_zero, add_zero, sub_zero] at r2 r7
  simp only [Fin.sum_univ_three]
  constructor
  · linarith only [r2]
  · linarith only [r7]

theorem slot_decoupling_on_cone (psi : Space → V)
    (hsmooth : ContDiffOn ℝ ∞ psi {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 psi x = 0) (q : Space) (hq : 0 < q 2) (j : Fin 3) :
    (∑ u : Fin 3, nablaCartesian (fun x => nablaCartesian psi x u) q u) ((2 : Fin 8), j) =
      -(∑ k : Fin 3, diagonalAd (modelHiggs q k) (diagonalAd (modelHiggs q k) (psi q))) ((2 : Fin 8), j) ∧
    (∑ u : Fin 3, nablaCartesian (fun x => nablaCartesian psi x u) q u) ((7 : Fin 8), j) =
      -(∑ k : Fin 3, diagonalAd (modelHiggs q k) (diagonalAd (modelHiggs q k) (psi q))) ((7 : Fin 8), j) := by
  have hopen : IsOpen {x : Space | 0 < x 2} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hlocal : Xi2 psi =ᶠ[nhds q] 0 := by
    filter_upwards [hopen.mem_nhds hq] with x hx
    exact hXi x hx
  exact slot_decoupling psi q hq ((hsmooth.contDiffAt (hopen.mem_nhds hq)).of_le (by norm_cast))
    hlocal j

end Input1StepADecouple066

#print axioms Input1StepADecouple066.slot_decoupling
#print axioms Input1StepADecouple066.slot_decoupling_on_cone
