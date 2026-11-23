import Input2ThreeDimensionalCore
import Definitions608R277
import S10Knot298
import Input2CanonicalAmbientRadial229
open KWSzaHtail258 KWSeamm280 KWHx608 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWTargetApproximation KWE3HExt146 KWA3OutputL2 KWEnergyStepC3S10Lean298 MeasureTheory Set
open scoped ContDiff ENNReal
set_option autoImplicit false
noncomputable section
namespace Input2AngularGraph

noncomputable def slots (L : ℂ→L[ℝ]ℝ) (w : X3→CValue) : SliceCorrection :=
  (fun x i k => L (w x (Fin.castAdd 4 i,k)),fun x i k=> L (w x (Fin.natAdd 4 i,k)))

theorem slots_core (L : ℂ→L[ℝ]ℝ) {w : X3→CValue} (h : Test603 w) : SliceCore (slots L w) := by
  have hh (rk : Fin 8 × Fin 3) : ContDiff ℝ ∞ (fun x => L (w x rk)) :=
    L.contDiff.comp (((EuclideanSpace.proj (𝕜:=ℂ) rk).restrictScalars ℝ).contDiff.comp h.1)
  have hs : tsupport (sliceValue (slots L w)) ⊆ tsupport w := by
    apply closure_mono
    intro x hx hzero
    exact hx (by simp [sliceValue,slots,hzero]; rfl)
  exact ⟨(contDiff_pi.mpr fun i => contDiff_pi.mpr fun k=>hh (Fin.castAdd 4 i,k)).prodMk
    (contDiff_pi.mpr fun i=>contDiff_pi.mpr fun k=>hh (Fin.natAdd 4 i,k)),
    h.2.1.of_isClosed_subset isClosed_closure hs,hs.trans h.2.2⟩

theorem action_parts (d : Data) (w : X3→CValue) (x : X3) (i : Fin 8 × Fin 3) :
    action603 d w x i = (Hpt d (slots Complex.reCLM w) x i : ℂ)+
      Complex.I*(Hpt d (slots Complex.imCLM w) x i : ℂ) := by
  unfold action603
  rw [show eT.symm (0,x)=insertTime 0 x from timeSpaceEquiv_symm_apply (0,x),
    transverseAt_restrict,transverseAt_restrict]
  rfl

theorem action_norm_sq (d : Data) (w : X3→CValue) (x : X3) :
    ‖action603 d w x‖^2=‖Hpt d (slots Complex.reCLM w) x‖^2+‖Hpt d (slots Complex.imCLM w) x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [action_parts, Complex.sq_norm]
  simp [Complex.normSq_apply,pow_two]

theorem weighted_norm_sq (w : X3→CValue) (x : X3) :
    ‖(x 2)⁻¹ • w x‖^2=yDensity (slots Complex.reCLM w) x+yDensity (slots Complex.imCLM w) x := by
  rw [norm_smul, mul_pow,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  rw [show (∑ v:Fin 8, ∑ k:Fin 3, ‖w x (v,k)‖^2) =
      (∑ v:Fin 4, ∑ k:Fin 3, ‖w x (Fin.castAdd 4 v,k)‖^2) +
      (∑ v:Fin 4, ∑ k:Fin 3, ‖w x (Fin.natAdd 4 v,k)‖^2) from @Fin.sum_univ_add ℝ _ 4 4 (fun v => ∑ k:Fin 3, ‖w x (v,k)‖^2)]
  simp only [yDensity,slots,Complex.reCLM_apply,Complex.imCLM_apply,Complex.sq_norm,
    Complex.normSq_apply,Real.norm_eq_abs,sq_abs,mul_add,←Finset.sum_add_distrib,
    Finset.mul_sum,div_pow]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

end Input2AngularGraph
