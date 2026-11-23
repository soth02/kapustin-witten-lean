import Input2ChargedKnotRemainder
import Input2AngularFullActionLinearity336
import CapArrow338
open Input2PolarTensorCore946 Input2PolarNullTransport925 KWSzaHtail258 KWTargetApproximation KWMinimumTarget
open KWStaticKWAlgebra KWSeamm280 KWA3StaticSlices Set Filter MeasureTheory
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

noncomputable def rawDifference (d : Data) (k : Fin 2) (R : ℝ) (n : Sphere3) : CValue→L[ℝ]CValue :=
  R • actualOp d (polarMap (KWTargetApproximation.center d k) (R,n)) -charge n k

theorem difference_complex (d : Data) (k : Fin 2) (R : ℝ) (n : Sphere3) (z : ℂ) (v : CValue) :
    rawDifference d k R n (z • v)=z • rawDifference d k R n v := by
  simp only [rawDifference,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,action_eq,charge_eq,
    Input2PolarTensorAction259.potential_smul,Input2AngularFullActionLinearity336.complexPot_smul,smul_sub]
  rw [smul_comm R z]

noncomputable def complexDifference (d : Data) (k : Fin 2) (R : ℝ) (n : Sphere3) : CValue→L[ℂ]CValue :=
  {toFun:=rawDifference d k R n
   map_add':=(rawDifference d k R n).map_add
   map_smul':=difference_complex d k R n
   cont:=(rawDifference d k R n).continuous}

theorem multipliers_small (d : Data) (hd : ValidData d) (hs : ScalarData d) (k : Fin 2)
    {ε : ℝ} (he : 0<ε) : ∃ ρ : ℝ, 0<ρ ∧ ∀ R ∈ Ioo 0 ρ, ∀ n : Sphere3, 0<(n:Euc3) 2 →
      ∀ v : CValue, ‖complexDifference d k R n v‖ ≤ ε*((n:Euc3) 2)⁻¹*‖v‖ := by
  obtain ⟨ρ,hρ,H⟩ := charged_remainder d hd hs k he
  refine ⟨ρ,hρ,fun R hR n hn v=>?_⟩
  have H' : ‖rawDifference d k R n‖ ≤ ε/((n:Euc3) 2) := by
    apply (le_div_iff₀ hn).2
    simpa only [mul_comm] using (H R hR n hn).le
  exact (rawDifference d k R n).le_opNorm v |>.trans (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right H' (norm_nonneg v))

theorem actual_continuous (d : Data) (hs : ScalarData d) : ContinuousOn (actualOp d) KWA3SliceCore.spatialH := by
  obtain ⟨hA,hP⟩ := KWBgSmooth258.smooth_from_scalar d hs.1
  exact coefficientMap.continuous.comp_continuousOn (hA.continuousOn.prodMk hP.continuousOn)

theorem radius_continuous (d : Data) (hs : ScalarData d) (k : Fin 2) (n : Sphere3) (hn : 0<(n:Euc3) 2) :
    ContinuousOn (fun R=>rawDifference d k R n) (Ioi 0) := by
  apply ContinuousOn.sub _ continuousOn_const
  apply continuousOn_id.smul
  apply (actual_continuous d hs).comp ((continuous_polarMap _).comp (continuous_id.prodMk continuous_const)).continuousOn
  intro R hR
  change 0<0+R*(n:Euc3) 2
  simpa only [zero_add] using mul_pos hR hn

theorem charge_measurable (k : Fin 2) : Measurable (fun n : Sphere3=>charge n k) := by
  have hcoord (j : Fin 3) : Measurable (fun n : Sphere3=>(n:Euc3) j) := ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val).measurable
  apply coefficientMap.continuous.measurable.comp
  apply Measurable.prodMk <;> apply measurable_pi_lambda <;> intro i <;> apply measurable_pi_lambda <;> intro j
  all_goals fin_cases i <;> fin_cases j <;> simp [staticA,staticPhi,Matrix.cons_val_two,Matrix.cons_val_three] <;> first | apply hcoord | apply (hcoord _).inv.add (hcoord _) | apply (hcoord _).inv.mul (measurable_const.mul (hcoord _))

theorem sphere_measurable (d : Data) (hs : ScalarData d) (k : Fin 2) {R : ℝ} (hR : 0<R) :
    AEStronglyMeasurable (fun n : Sphere3=>rawDifference d k R n) sigma := by
  let H := {n : Sphere3 | 0<(n:Euc3) 2}
  have hH : MeasurableSet H := measurableSet_lt measurable_const ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val).measurable
  have h : ContinuousOn (fun n : Sphere3=>actualOp d (polarMap (KWTargetApproximation.center d k) (R,n))) H := by
    apply (actual_continuous d hs).comp ((continuous_polarMap _).comp (continuous_const.prodMk continuous_id)).continuousOn
    intro n hn
    change 0<0+R*(n:Euc3) 2
    simpa only [zero_add] using mul_pos hR hn
  exact (h.aestronglyMeasurable hH).const_smul R |>.sub (charge_measurable k).aestronglyMeasurable

end Input2KnotRecovery
