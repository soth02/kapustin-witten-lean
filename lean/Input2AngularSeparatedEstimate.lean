import Input2PolarTestBound
import Input2PolarHardyTransport
open MeasureTheory Set KWSzaHtail258 KWTargetApproximation KWMinimumTarget
open Input2PolarTensorCore946 Input2PolarNullTransport925 Input2KnotRecovery
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Input2AngularGraph

theorem separated_action (d : Data) (k : Fin 2) {ρ ε : ℝ} (hε : 0≤ε)
    (hA : ∀ R∈Ioo 0 ρ,∀ n : Sphere3, 0<(n:Euc3) 2→ (n:Euc3) 2*‖remainderOp d k R n‖≤ε)
    {f : Euc3→CValue} (hf : ContDiff ℝ ∞ f) (φ : ℝ→ℂ)
    (hp : Integrable (fun R=>‖deriv φ R‖^2)) (hq : Integrable (fun R=>‖φ R/(R:ℂ)‖^2))
    (hv : MemLp (fun n : Sphere3=>f (n:Euc3)) 2 sigma) (hb : MemLp (modelAction f) 2 sigma)
    (hw : MemLp (fun n : Sphere3=>((n:Euc3) 2)⁻¹ • f (n:Euc3)) 2 sigma) :
    (∫ p, ‖actionProfile d (KWTargetApproximation.center d k) ρ (flatTest k f) φ p‖^2 ∂ν) ≤
    3*((∫ R:ℝ,‖deriv φ R‖^2)*(∫ n : Sphere3,‖f (n:Euc3)‖^2 ∂sigma)+
      (∫ R:ℝ,‖φ R/(R:ℂ)‖^2)*(∫ n,‖modelAction f n‖^2 ∂sigma)+
      (∫ R:ℝ,‖φ R/(R:ℂ)‖^2)*(ε^2*(∫ n : Sphere3,‖((n:Euc3) 2)⁻¹ • f (n:Euc3)‖^2 ∂sigma))) := by
  let P := fun R:ℝ=>‖deriv φ R‖^2
  let Q := fun R:ℝ=>‖φ R/(R:ℂ)‖^2
  let V := fun n:Sphere3=>‖f (n:Euc3)‖^2
  let B := fun n:Sphere3=>‖modelAction f n‖^2
  let W := fun n:Sphere3=>‖((n:Euc3) 2)⁻¹ • f (n:Euc3)‖^2
  have i1 := hp.mul_prod ((memLp_two_iff_integrable_sq_norm hv.1).mp hv)
  have i2 := hq.mul_prod ((memLp_two_iff_integrable_sq_norm hb.1).mp hb)
  have i3 := hq.mul_prod (((memLp_two_iff_integrable_sq_norm hw.1).mp hw).const_mul (ε^2))
  have hi : Integrable (fun p:ℝ×Sphere3=>3*(P p.1*V p.2+Q p.1*B p.2+Q p.1*(ε^2*W p.2))) ν :=
    ((i1.add i2).add i3).const_mul _
  have hn : ∀ᵐ (n:Sphere3) ∂sigma, 0<(n:Euc3) 2 := ae_restrict_mem (isOpen_lt continuous_const
    ((EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).continuous.comp continuous_subtype_val)).measurableSet
  have he := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _=>sq_nonneg _) hi
    ((Measure.quasiMeasurePreserving_snd (μ:=(volume:Measure ℝ)) (ν:=sigma)).ae hn |>.mono
      fun p h=>action_bound d k hε hA hf φ p h)
  refine he.trans_eq ?_
  have hadd := integral_add (i1.add i2) i3
  simp only [Pi.add_apply] at hadd
  simp only [P,Q,V,B,W,ν,integral_const_mul]
  rw [hadd,integral_add i1 i2]
  have E1 := integral_prod_mul (μ := (volume:Measure ℝ)) (ν := sigma) P V
  have E2 := integral_prod_mul (μ := (volume:Measure ℝ)) (ν := sigma) Q B
  have E3 := integral_prod_mul (μ := (volume:Measure ℝ)) (ν := sigma) Q (fun n=>ε^2*W n)
  change 3*((∫ p:ℝ×Sphere3, P p.1*V p.2 ∂ν)+(∫ p:ℝ×Sphere3, Q p.1*B p.2 ∂ν)+
    (∫ p:ℝ×Sphere3, Q p.1*(ε^2*W p.2) ∂ν)) = _
  rw [E1,E2,E3,integral_const_mul]

end Input2AngularGraph
