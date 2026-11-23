import Input2KnotCoreWeakEquation
import Input2KnotOriginalAngularGraph
import Input2KnotTwistedMultiplier
import Input2AngularMultiplierFamily
import Input2AngularWeakClosure
import Input2Knot1Assembler566
open KWTargetApproximation KWMinimumTarget KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946
open Input2PolarNullTransport925 Input2ActualGammaL2Isometry998 MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

def angularHardy (C : Submodule ℂ Ang) (B : C→ₗ[ℂ]C) (L : ℝ) : Prop :=
  ∀ w : C, eLpNorm (Input2AngularGraph.weighted (w:Ang)) 2 sigma ≤ ENNReal.ofReal (L*(‖(B w:Ang)‖+‖(w:Ang)‖))

def angularGap (C : Submodule ℂ Ang) (B : C→ₗ[ℂ]C) : Prop := ∀ w : C, (3/4:ℝ)*‖(w:Ang)‖ ≤ ‖(B w:Ang)‖

theorem closed_weak (C : Submodule ℂ Ang) (B : C→ₗ[ℂ]C) (hC : domainLaw C) (hB : actionLaw C B)
    (d : Data) (hs : ScalarData d) (u : (Input2ActualDomain.core d hs.1).adjoint.domain)
    (heq : (Input2ActualDomain.core d hs.1).adjoint u=Complex.I • (u:Phys)) (k : Fin 2) (ρ δ : ℝ) (hr : 0<ρ)
    (M : ℝ→(graphOp C B).closure.domain→ₗ[ℂ]Ang)
    (hm : ∀ R∈Ioo 0 ρ,∀ v, (M R v : Sphere3→CValue)=ᵐ[sigma] fun n=>physicalMultiplier d k R n ((v:Ang) n))
    (hMb : ∀ R∈Ioo 0 ρ,∀ v, ‖M R v‖≤δ*(‖(graphOp C B).closure v‖+‖(v:Ang)‖))
    (φ : ℝ→ℂ) (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hS : tsupport φ⊆Ioo 0 ρ) :
    let T := graphOp C B
    let U := polar (KWTargetApproximation.center d k) ρ hr (u:Phys)
    ∀ v : T.closure.domain,
      IntegrableOn (fun R=>⟪Input2AngularGraph.left T commonGamma (twist k) M φ v R,U R⟫_ℂ) (Ioo 0 ρ) ∧
      IntegrableOn (fun R=>⟪Input2AngularGraph.right T (twist k) φ v R,Complex.I • U R⟫_ℂ) (Ioo 0 ρ) ∧
      (∫ R in Ioo 0 ρ,⟪Input2AngularGraph.left T commonGamma (twist k) M φ v R,U R⟫_ℂ)=
        ∫ R in Ioo 0 ρ,⟪Input2AngularGraph.right T (twist k) φ v R,Complex.I • U R⟫_ℂ := by
  intro T U
  have hT : T.IsClosable := (Input2AngularSAActual539.actual_angular_selfAdjoint C hC B hB).1
  have hU : MemLp (U : ℝ→Ang) 2 (volume.restrict (Ioo 0 ρ)) := (Lp.memLp U).restrict _
  apply Input2AngularGraph.weak_from_core T hT commonGamma (twist k) ρ δ M hMb _ _ hU (hU.const_smul Complex.I) φ hp hc hS
  intro w
  obtain ⟨f,had,hw,hb⟩ := graph_rep C B hC hB w
  let z : T.closure.domain := ⟨w.val,T.le_closure.1 w.2⟩
  have hh := core_weak d hs u heq k ρ hr φ hp hc hS f had.1 had.2 w.val (T w) hw hb (fun R=>M R z)
    (fun R hR=>hm R hR z)
  simpa only [Input2AngularGraph.left,Input2AngularGraph.right,Input2AngularGraph.core_action,coreLeft,z] using hh

/-- The graph's gap and inverse-height core bound imply the actual local inverse-radius mass
for a positive defect on each of the two original physical knots. -/
theorem mass_from_angular (C : Submodule ℂ Ang) (B : C→ₗ[ℂ]C) (hC : domainLaw C) (hB : actionLaw C B)
    (hg : angularGap C B) (L : ℝ) (hL : 0≤L) (hHardy : angularHardy C B L)
    (d : Data) (hd : ValidData d) (hs : ScalarData d) (k : Fin 2) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ (u : (Input2ActualDomain.core d hs.1).adjoint.domain),
      (Input2ActualDomain.core d hs.1).adjoint u=Complex.I • (u:Phys) →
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
  intro u heq
  let U := polar (KWTargetApproximation.center d k) ρ hr (u:Phys)
  have hU : MemLp (U : ℝ→Ang) 2 (volume.restrict I) := (Lp.memLp U).restrict I
  have hF := hU.const_smul Complex.I
  apply radial_mass _ ρ hr
  apply Input2Knot1Assembler566.literal_radial_inverse_mass_conj C hC B hB T rfl G (fun _=>rfl)
    (3/4) (by norm_num) hg (twist k) (fun v=>commutes998 _ _ v) ρ (1/8) hr (by norm_num) (by norm_num)
    M hMb' hMc (fun R=>U R) (fun R=>Complex.I • U R) hU hF
  exact closed_weak C B hC hB d hs u heq k ρ _ hr M hm hMb'

theorem domain_from_angular (d : Data) (C : Submodule ℂ Ang) (B : C→ₗ[ℂ]C) (hC : domainLaw C) (hB : actionLaw C B)
    (hg : angularGap C B) (L : ℝ) (hL : 0≤L) (hHardy : angularHardy C B L) :
    Input2ActualDomain.DomainPackage d := by
  apply (Input2ActualDomain.domain_iff_defect_knot_mass d).mpr
  intro hd hs u he
  obtain ⟨p,hp,h0⟩ := mass_from_angular C B hC hB hg L hL hHardy d hd hs 0
  obtain ⟨m,hm,h1⟩ := mass_from_angular C B hC hB hg L hL hHardy d hd hs 1
  exact ⟨min p m,lt_min hp hm,Input2ActualDomain.knotMass_mono (h0 u he) (min_le_left ..),
    Input2ActualDomain.knotMass_mono (h1 u he) (min_le_right ..)⟩

/-- The graph bound may be derived using the physical data after validity and the scalar 
equation are available. Its constant need only be fixed for that datum. -/
theorem domain_at_data (d : Data)
    (H : ∀ (_hd : ValidData d) (_hs : ScalarData d), ∃ (C : Submodule ℂ Ang) (B : C→ₗ[ℂ]C),
      domainLaw C ∧ actionLaw C B ∧ angularGap C B ∧ ∃ L : ℝ, 0≤L ∧ angularHardy C B L) :
    Input2ActualDomain.DomainPackage d := by
  apply (Input2ActualDomain.domain_iff_defect_knot_mass d).mpr
  intro hd hs
  obtain ⟨C,B,hC,hB,hg,L,hL,hHardy⟩ := H hd hs
  exact ((Input2ActualDomain.domain_iff_defect_knot_mass d).mp
    (domain_from_angular d C B hC hB hg L hL hHardy)) hd hs

end Input2KnotRecovery
