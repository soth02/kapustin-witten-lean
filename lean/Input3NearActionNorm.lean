import Input3NearSplitBounds
import Input3ChartShellTransfer

open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel KWFprime255
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3Shell

theorem near_close {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {A C : ℝ}
    (hA : NearEstimates ζ A) (hC : NearCancellation ζ C)
    (i : Fin 5) {H : Point → KWFmu370.St} (hc : ContinuousOn H KWMW272.Slab)
    (hP : KWGraph545.PeriodicInterior 0 H) (hb : ChartBdd H) {p p' : Point}
    (hp : p ∈ KWMW268.Q0box 0) (hp' : p' ∈ KWMW268.Q0box 0)
    (hd : 0 < rT p p') (hs : rT p p' ≤ p 3/1024) :
    ‖part (near ζ i) H p-part (near ζ i) H p'‖ ≤
      (2048*A+4*C)*NN H*(rT p p'/p 3)^(1/3:ℝ) := by
  let K := near ζ i
  let O := outside p (rT p p')
  let E := Oᶜ
  let F := applyKernel K H p
  let G := applyKernel K H p'
  let V := H p'-H p
  let M := movingTerm K H p p'
  let g := (rT p p'/p 3)^(1/3:ℝ)
  obtain ⟨hN,hR⟩ := bounds hb
  have hO : MeasurableSet O := outside_meas ..
  have hF : Integrable F sourceMeasure := (split_integrable hζ i H hc hP hb hp).1
  have hG : Integrable G sourceMeasure := (split_integrable hζ i H hc hP hb hp').1
  obtain ⟨hKi,hKm⟩ := matrix_moving_trunc hζ hA hC i hp hp' rfl hd hs
  have hVI : IntegrableOn (fun q => K p' q V) O sourceMeasure :=
    (ContinuousLinearMap.apply ℝ KWFmu370.St V).integrable_comp hKi
  have eq (q : Point) : F q-G q = M q + K p' q V := by
    simp only [F,G,V,M,applyKernel,movingTerm,ContinuousLinearMap.sub_apply,map_sub]
    abel
  have hMI : IntegrableOn M O sourceMeasure := by
    apply ((hF.integrableOn.sub hG.integrableOn).sub hVI).congr
    exact Filter.Eventually.of_forall fun q => by change F q-G q-K p' q V = M q; rw [eq,add_sub_cancel_right]
  have eO : (∫ q in O, F q ∂sourceMeasure) - (∫ q in O, G q ∂sourceMeasure) =
      (∫ q in O, M q ∂sourceMeasure) + (∫ q in O, K p' q ∂sourceMeasure) V := by
    rw [← integral_sub hF.integrableOn hG.integrableOn]
    simp_rw [eq]
    rw [integral_add hMI hVI,ContinuousLinearMap.integral_apply hKi]
  have ef := integral_add_compl hO hF
  have eg := integral_add_compl hO hG
  have total : part K H p - part K H p' =
      ((∫ q in E, F q ∂sourceMeasure)-(∫ q in E, G q ∂sourceMeasure)) +
      ((∫ q in O, M q ∂sourceMeasure)+(∫ q in O, K p' q ∂sourceMeasure) V) := by
    rw [← eO]
    change (∫ q, F q ∂sourceMeasure)-(∫ q, G q ∂sourceMeasure) = _
    rw [← ef,← eg]
    dsimp only [E]; abel
  obtain ⟨h1,h2⟩ := inside_integrals hζ hA i hc hP hb hp hp' rfl hd hs
  have h3 := exterior_integral hζ hA i hc hP hb hp hp' rfl hd hs
  have hV : ‖V‖ ≤ 2*NN H*g := by
    dsimp [V,g]
    rw [norm_sub_rev]
    exact torus_increment hc hP hN hR (closed_of_Q hp) (closed_of_Q hp') (by linarith [hp.2.1])
  have h4 := ((∫ q in O, K p' q ∂sourceMeasure).le_opNorm V).trans
    (mul_le_mul hKm hV (norm_nonneg _) (by linarith [hC.1,hA.1]))
  rw [total]
  refine (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) (norm_add_le ..)).trans ?_)
  have hg : 0 ≤ g := Real.rpow_nonneg (div_nonneg hd.le hp.2.1.le) _
  change (‖∫ q in E, F q ∂sourceMeasure‖ + ‖∫ q in E, G q ∂sourceMeasure‖) +
      (‖∫ q in O, M q ∂sourceMeasure‖+‖(∫ q in O,K p' q ∂sourceMeasure) V‖) ≤ _
  apply (add_le_add (add_le_add h1 h2) (add_le_add h3 h4)).trans
  change _ ≤ (2048*A+4*C)*NN H*g
  change 384*A*NN H*g + 384*A*NN H*g + (96*A*NN H*g + (C+32*A)*(2*NN H*g)) ≤ _
  nlinarith [mul_nonneg (mul_nonneg hA.1 hN) hg,mul_nonneg (mul_nonneg hC.1 hN) hg]

/-- The whole near part in the original supremum-plus-Hölder norm, with constants fixed
before every source field, output height, and one of the five original rows. -/
theorem near_norm {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {A C : ℝ}
    (hA : NearEstimates ζ A) (hC : NearCancellation ζ C)
    (i : Fin 5) {H : Point → KWFmu370.St} (hc : ContinuousOn H KWMW272.Slab)
    (hP : KWGraph545.PeriodicInterior 0 H) (hb : ChartBdd H) :
    ChartBdd (part (near ζ i) H) ∧ NN (part (near ζ i) H) ≤ (16768*A+8*C)*NN H := by
  have hN := (bounds hb).1
  have h := chart_transfer (part (near ζ i) H) (v:=384*A*NN H) (w:=(2048*A+4*C)*NN H)
    (mul_nonneg (by linarith [hA.1]) hN) (mul_nonneg (by linarith [hA.1,hC.1]) hN)
    (fun _ hp => near_value hζ hA i hc hP hb hp)
    (fun _ hp _ hp' _ hd hs => near_close hζ hA hC i hc hP hb hp hp' hd hs)
  exact ⟨h.1,h.2.trans_eq (by ring)⟩

end Input3Shell
