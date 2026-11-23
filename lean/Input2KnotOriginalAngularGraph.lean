import Input2KnotChargedTests
import Input2RepresentedAngularGraph336
open KWTargetApproximation KWMinimumTarget KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946
open Input2PolarNullTransport925 Input2ActualRadialClifford268 Input2ActualAngularPrincipal268 Input2ChargeOnePotentialClifford269
open MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

abbrev Op := Ang →ₗ.[ℂ] Ang

def allowed (f : Euc3→CValue) : Prop := ContDiff ℝ ∞ f ∧
  tsupport (fun n : Sphere3=>f (n:Euc3)) ⊆ {n : Sphere3 | 0<(n:Euc3) 2}

noncomputable def literalAction (f : Euc3→CValue) (q : Euc3) : CValue :=
  (∑ j : Fin 3,tangentialC (fun i=>q i) j (fderiv ℝ f q (axis j)))-
  radialGamma (fun i=>q i) (complexPot (fun i=>q i) ((q 2)⁻¹+q 2) (q 2)⁻¹ (q 0) (q 1) (f q))-f q

theorem original_action (f : Euc3→CValue) (n : Sphere3) : modelAction f n=literalAction f (n:Euc3) := by
  simp only [modelAction,angJet,literalAction,charge_eq,show phaseSign 0=1 by rfl,one_mul]

def domainLaw (C : Submodule ℂ Ang) : Prop := ∀ x : Ang, x∈C ↔ ∃ f : Euc3→CValue, allowed f ∧
  ∃ hi : MemLp (fun n : Sphere3=>f (n:Euc3)) 2 sigma, hi.toLp _=x

def actionLaw (C : Submodule ℂ Ang) (B : C→ₗ[ℂ]C) : Prop :=
  ∀ (f : Euc3→CValue), allowed f → ∀ (hi : MemLp (fun n : Sphere3=>f (n:Euc3)) 2 sigma)
    (ho : MemLp (fun n : Sphere3=>literalAction f (n:Euc3)) 2 sigma), ∃ hx : hi.toLp _∈C,
     (B ⟨hi.toLp _,hx⟩:Ang)=ho.toLp _

theorem original_graph_exists : ∃ (C : Submodule ℂ Ang) (B : C→ₗ[ℂ]C), domainLaw C ∧ actionLaw C B := by
  obtain ⟨C,hC,_⟩ := Input2AngularCoreSubmodule336.represented_core_submodule
  obtain ⟨B,⟨hB,_⟩,_⟩ := Input2RepresentedAngularGraph336.represented_endomorphism_graph C hC
  exact ⟨C,B,hC,hB⟩

noncomputable def graphOp (C : Submodule ℂ Ang) (B : C→ₗ[ℂ]C) : Op := ⟨C,C.subtype ∘ₗ B⟩

theorem graph_rep (C : Submodule ℂ Ang) (B : C→ₗ[ℂ]C) (hC : domainLaw C) (hB : actionLaw C B)
    (w : (graphOp C B).domain) : ∃ f : Euc3→CValue, allowed f ∧
      ((w:Ang):Sphere3→CValue)=ᵐ[sigma] (fun n=>f (n:Euc3)) ∧
      ((graphOp C B w:Ang):Sphere3→CValue)=ᵐ[sigma] modelAction f := by
  obtain ⟨f,hf,hi,hiw⟩ := (hC (w:Ang)).mp w.property
  have ho := (Input2AngularActionClass332.full_action_class f hf.1 hf.2).1
  obtain ⟨hx,e⟩ := hB f hf hi ho
  have e' : (⟨hi.toLp _,hx⟩:C)=w := Subtype.ext hiw
  rw [e'] at e
  refine ⟨f,hf,?_,?_⟩
  · rw [←hiw];exact hi.coeFn_toLp
  · change ((B w:Ang):Sphere3→CValue)=ᵐ[sigma] modelAction f
    rw [e];exact ho.coeFn_toLp.trans (.of_forall fun n=>(original_action f n).symm)

end Input2KnotRecovery
