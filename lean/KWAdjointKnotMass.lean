import KWAdjointKnotEquation

open KWTargetApproximation KWMinimumTarget KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946
open Input2PolarNullTransport925 Input2ActualGammaL2Isometry998 MeasureTheory Set Filter Input2KnotRecovery
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace KWAdjointCurvature

theorem closed_weak (C : Submodule ℂ Ang) (B : C→ₗ[ℂ]C) (hC : domainLaw C) (hB : actionLaw C B)
    (d : Data) (hs : ScalarData d) (u : (Input2ActualDomain.core d hs.1).adjoint.domain)
    (k : Fin 2) (ρ δ : ℝ) (hr : 0<ρ)
    (M : ℝ→(graphOp C B).closure.domain→ₗ[ℂ]Ang)
    (hm : ∀ R∈Ioo 0 ρ,∀ v, (M R v : Sphere3→CValue)=ᵐ[sigma] fun n=>physicalMultiplier d k R n ((v:Ang) n))
    (hMb : ∀ R∈Ioo 0 ρ,∀ v, ‖M R v‖≤δ*(‖(graphOp C B).closure v‖+‖(v:Ang)‖))
    (φ : ℝ→ℂ) (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hS : tsupport φ⊆Ioo 0 ρ) :
    let T := graphOp C B
    let U := polar (KWTargetApproximation.center d k) ρ hr (u:Phys)
    ∀ v : T.closure.domain,
      IntegrableOn (fun R=>⟪Input2AngularGraph.left T commonGamma (twist k) M φ v R,U R⟫_ℂ) (Ioo 0 ρ) ∧
      IntegrableOn (fun R=>⟪Input2AngularGraph.right T (twist k) φ v R,(polar (KWTargetApproximation.center d k) ρ hr ((Input2ActualDomain.core d hs.1).adjoint u)) R⟫_ℂ) (Ioo 0 ρ) ∧
      (∫ R in Ioo 0 ρ,⟪Input2AngularGraph.left T commonGamma (twist k) M φ v R,U R⟫_ℂ)=
        ∫ R in Ioo 0 ρ,⟪Input2AngularGraph.right T (twist k) φ v R,(polar (KWTargetApproximation.center d k) ρ hr ((Input2ActualDomain.core d hs.1).adjoint u)) R⟫_ℂ := by
  intro T U
  have hT : T.IsClosable := (Input2AngularSAActual539.actual_angular_selfAdjoint C hC B hB).1
  have hU : MemLp (U : ℝ→Ang) 2 (volume.restrict (Ioo 0 ρ)) := (Lp.memLp U).restrict _
  apply Input2AngularGraph.weak_from_core T hT commonGamma (twist k) ρ δ M hMb _ _ hU ((Lp.memLp (polar (KWTargetApproximation.center d k) ρ hr ((Input2ActualDomain.core d hs.1).adjoint u))).restrict _) φ hp hc hS
  intro w
  obtain ⟨f,had,hw,hb⟩ := graph_rep C B hC hB w
  let z : T.closure.domain := ⟨w.val,T.le_closure.1 w.2⟩
  have hh := KWAdjointCurvature.core_weak d hs u k ρ hr φ hp hc hS f had.1 had.2 w.val (T w) hw hb (fun R=>M R z)
    (fun R hR=>hm R hR z)
  simpa only [Input2AngularGraph.left,Input2AngularGraph.right,Input2AngularGraph.core_action,coreLeft,z] using hh


theorem mass_from_angular (C : Submodule ℂ Ang) (B : C→ₗ[ℂ]C) (hC : domainLaw C) (hB : actionLaw C B)
    (hg : angularGap C B) (L : ℝ) (hL : 0≤L) (hHardy : angularHardy C B L)
    (d : Data) (hd : ValidData d) (hs : ScalarData d) (k : Fin 2) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ (u : (Input2ActualDomain.core d hs.1).adjoint.domain),
      Input2ActualDomain.KnotMass (KWTargetApproximation.center d k) ρ u := by
  let T := graphOp C B
  let G := commonGamma
  have hT : T.IsClosable := (Input2AngularSAActual539.actual_angular_selfAdjoint C hC B hB).1
  let ε : ℝ := 1/(8*(L+1))
  have he : 0<ε := by dsimp [ε];positivity
  have hδ : ε*L≤1/8 := calc
    ε*L ≤ ε*(L+1) := mul_le_mul_of_nonneg_left (by linarith) he.le
    _ = 1/8 := by dsimp [ε];field_simp [show L+1≠0 by linarith];ring
  obtain ⟨ρ,hr,hsmall⟩ := physical_multiplier_bound d hd hs k he
  let I := Ioo 0 ρ
  have hN := Input2AngularGraph.weighted_closure T hT L hL hHardy
  obtain ⟨M,hm,hMb,hMc⟩ := Input2AngularGraph.multiplier_family T I L ε he.le hN (physicalMultiplier d k)
    hsmall (fun R hR=>multiplier_product d hs k hR.1) (fun R _ n _=>multiplier_complex d k R n)
    (fun n hn z=>(multiplier_radius d hs k n hn z).mono (fun _ h=>h.1))
  have hMb' (R : ℝ) (hR : R∈I) (v : T.closure.domain) : ‖M R v‖≤(1/8:ℝ)*(‖T.closure v‖+‖(v:Ang)‖) :=
    (hMb R hR v).trans (mul_le_mul_of_nonneg_right hδ (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  refine ⟨ρ,hr,?_⟩
  intro u
  let U := polar (KWTargetApproximation.center d k) ρ hr (u:Phys)
  have hU : MemLp (U : ℝ→Ang) 2 (volume.restrict I) := (Lp.memLp U).restrict I
  have hF : MemLp ((polar (KWTargetApproximation.center d k) ρ hr ((Input2ActualDomain.core d hs.1).adjoint u)) : ℝ→Ang) 2 (volume.restrict I) := (Lp.memLp _).restrict _
  apply radial_mass _ ρ hr
  apply Input2Knot1Assembler566.literal_radial_inverse_mass_conj C hC B hB T rfl G (fun _=>rfl)
    (3/4) (by norm_num) hg (twist k) (fun v=>commutes998 _ _ v) ρ (1/8) hr (by norm_num) (by norm_num)
    M hMb' hMc (fun R=>U R) (fun R=>(polar (KWTargetApproximation.center d k) ρ hr ((Input2ActualDomain.core d hs.1).adjoint u)) R) hU hF
  exact KWAdjointCurvature.closed_weak C B hC hB d hs u k ρ _ hr M hm hMb'


end KWAdjointCurvature
