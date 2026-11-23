import Input2TensorHardy
import Input2AngularSeparatedEstimate
import Input2AngularRadialBump
import Input2HardyAbsorption
import Input2KnotOriginalAngularGraph
open MeasureTheory Set KWSzaHtail258 KWTargetApproximation KWMinimumTarget
open Input2PolarTensorCore946 Input2PolarNullTransport925 Input2KnotRecovery
open scoped ContDiff ENNReal
set_option autoImplicit false
noncomputable section
namespace Input2AngularGraph

private theorem sq_of_rep (v : K) (f : Sphere3→CValue) (h : (v:Sphere3→CValue)=ᵐ[σ] f) :
    (∫ n, ‖f n‖^2 ∂sigma)=‖v‖^2 := by
  rw [Input2CanonicalAmbientRadial229.l2_norm_sq_eq_integral]
  exact integral_congr_ae (h.mono (fun n e=>by simp only [e]))

private theorem actual_norm_absorb {c ε : ℝ} (hc : 0≤c) (hes : 3*c^2*ε^2≤1/2)
    (f : Euc3→CValue) (φ : ℝ→ℂ) (P Q D : ℝ)
    (hP : P = ∫ R:ℝ,‖deriv φ R‖^2) (hQ : Q = ∫ R:ℝ,‖φ R/(R:ℂ)‖^2) (hpos : 0<Q)
    (w b z : K) (hw : (w:Sphere3→CValue)=ᵐ[σ] fun n=>f (n:Euc3))
    (hb : (b:Sphere3→CValue)=ᵐ[σ] modelAction f)
    (hz : (z:Sphere3→CValue)=ᵐ[σ] fun n=>((n:Euc3) 2)⁻¹ • f (n:Euc3))
    (ht : (∫ p : ℝ×Sphere3, ‖φ p.1/(p.1:ℂ)‖^2*‖((p.2:Euc3) 2)⁻¹ • pack (flatTest 0 f (p.2:Euc3))‖^2 ∂ν) ≤ c^2*D)
    (hact : D ≤ 3*(P*(∫ n : Sphere3,‖f (n:Euc3)‖^2 ∂sigma)+Q*(∫ n,‖modelAction f n‖^2 ∂sigma)+
       Q*(ε^2*(∫ n : Sphere3,‖((n:Euc3) 2)⁻¹ • f (n:Euc3)‖^2 ∂sigma)))) :
    ‖z‖ ≤ Real.sqrt (6*c^2*(P+Q)/Q)*(‖b‖+‖w‖) := by
  have hwcol (n:Sphere3) : ‖((n:Euc3) 2)⁻¹ • pack (flatTest 0 f (n:Euc3))‖^2=
      ‖((n:Euc3) 2)⁻¹ • f (n:Euc3)‖^2 := by rw [flat_value,norm_smul,norm_smul,LinearIsometryEquiv.norm_map]
  simp_rw [hwcol] at ht
  have hprod := integral_prod_mul (μ:=(volume:Measure ℝ)) (ν:=sigma)
    (fun R:ℝ=>‖φ R/(R:ℂ)‖^2) (fun n:Sphere3=>‖((n:Euc3) 2)⁻¹ • f (n:Euc3)‖^2)
  rw [hprod,←hQ,sq_of_rep z _ hz] at ht
  rw [sq_of_rep w _ hw,sq_of_rep b _ hb,sq_of_rep z _ hz] at hact
  exact absorb c ε P Q ‖w‖ ‖b‖ ‖z‖ hc hes (hP ▸ integral_nonneg (fun _=>sq_nonneg _)) hpos
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (ht.trans (mul_le_mul_of_nonneg_left hact (sq_nonneg c)))

private theorem eLpNorm_of_weighted_representative (w : K) (g : Sphere3→CValue) (hm : MemLp g 2 sigma)
    (hr : weighted w=ᵐ[σ] g) (A : ℝ) (h : ‖hm.toLp g‖≤A) : eLpNorm (weighted w) 2 σ ≤ ENNReal.ofReal A := by
  rw [eLpNorm_congr_ae hr]
  have he := ENNReal.ofReal_le_ofReal h
  rw [Lp.norm_toLp,ENNReal.ofReal_toReal hm.2.ne] at he
  exact he

/-- For the actual represented charge-one angular graph, physical static coercivity
and the uniform two-knot model comparison control the singular multiplier at the equator. -/
theorem original_core_hardy (d : Data) (hd : ValidData d) (hs : ScalarData d)
    (C : Submodule ℂ K) (B : C→ₗ[ℂ]C) (hC : domainLaw C) (hB : actionLaw C B) :
    ∃ L : ℝ, 0≤L ∧ ∀ w:C,
      eLpNorm (weighted (w:K)) 2 σ ≤ ENNReal.ofReal (L*(‖(B w:K)‖+‖(w:K)‖)) := by
  obtain ⟨c,hc,H⟩ := tensor_hardy d hd hs
  obtain ⟨ε,hε,hes⟩ := absorption_scale c hc
  obtain ⟨ρ,hρ,hA⟩ := charged_remainder d hd hs (0:Fin 2) hε
  obtain ⟨φ,hφ,hcomp,hinside,hprime,hdiv,hpos⟩ := radial_bump ρ hρ
  let P := ∫ R:ℝ, ‖deriv φ R‖^2
  let Q := ∫ R:ℝ, ‖φ R/(R:ℂ)‖^2
  let L := Real.sqrt (6*c^2*(P+Q)/Q)
  refine ⟨L,Real.sqrt_nonneg _,fun w=>?_⟩
  obtain ⟨f,hf,hw,hb⟩ := graph_rep C B hC hB w
  have hm := test_weighted_memLp f hf.1 hf.2
  let z := hm.toLp _
  have zrep : (z:Sphere3→CValue)=ᵐ[σ] (fun n : Sphere3=>((n:Euc3) 2)⁻¹ • f (n:Euc3)) := hm.coeFn_toLp
  have hact := separated_action d 0 hε.le (fun R hR n hn=>(hA R hR n hn).le) hf.1 φ hprime hdiv
    ((Lp.memLp (w:K)).ae_eq hw) ((Lp.memLp (B w:K)).ae_eq hb) hm
  have hsupp : tsupport (fun n:Sphere3=>flatTest 0 f (n:Euc3))⊆{n:Sphere3|0<(n:Euc3) 2} := by rw [flat_support];exact hf.2
  have ht := H (KWTargetApproximation.center d 0) ρ hρ (flatTest 0 f) (flat_smooth 0 hf.1) φ hφ hcomp hinside hsupp
  have hz := actual_norm_absorb hc hes f φ P Q _ rfl rfl hpos (w:K) (B w:K) z hw hb zrep ht hact
  have he : weighted (w:K)=ᵐ[σ] (fun n : Sphere3=>((n:Euc3) 2)⁻¹ • f (n:Euc3)) :=
    hw.mono fun n e=>by simp only [weighted,e]
  exact eLpNorm_of_weighted_representative (w:K) _ hm he _ hz

theorem original_closed_hardy (d : Data) (hd : ValidData d) (hs : ScalarData d)
    (C : Submodule ℂ K) (B : C→ₗ[ℂ]C) (hC : domainLaw C) (hB : actionLaw C B)
    :
    ∃ L : ℝ, 0≤L ∧ ∀ v:(graphOp C B).closure.domain, ∃ hm : MemLp (weighted v.val) 2 σ,
      ‖hm.toLp (weighted v.val)‖≤L*(‖(graphOp C B).closure v‖+‖v.val‖) := by
  obtain ⟨L,hL,h⟩ := original_core_hardy d hd hs C B hC hB
  let T : Input2AngularGraph.Op := graphOp C B
  have hdense : Dense (T.domain.carrier:Set K) := Input2AngularSALiteral538.core_dense C hC
  have symm : T.IsFormalAdjoint T := Input2RepresentedSymmetric516.represented_symmetric C hC B hB
  have hclose : T.IsClosable := (Input2AdjointGraph479.adjoint_isClosed T hdense).isClosable.leIsClosable
    (LinearPMap.IsFormalAdjoint.le_adjoint hdense symm)
  exact ⟨L,hL,weighted_closure (graphOp C B) hclose L hL h⟩

/-- The 1044 graph exists with the same bound on its full minimal domain. -/
theorem exists_graph_hardy (d : Data) (hd : ValidData d) (hs : ScalarData d) :
    ∃ (C : Submodule ℂ K) (B : C→ₗ[ℂ]C), domainLaw C ∧ actionLaw C B ∧
      ∃ L : ℝ, 0≤L ∧ ∀ v:(graphOp C B).closure.domain, ∃ hm : MemLp (weighted v.val) 2 σ,
        ‖hm.toLp (weighted v.val)‖≤L*(‖(graphOp C B).closure v‖+‖v.val‖) := by
  obtain ⟨C,B,hC,hB⟩ := original_graph_exists
  exact ⟨C,B,hC,hB,original_closed_hardy d hd hs C B hC hB⟩

end Input2AngularGraph
