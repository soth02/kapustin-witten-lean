import Input2FrameDecode
import Input2MeridianTestEnergy
set_option autoImplicit false
noncomputable section
open KWSzaHtail258 Input2MovingGamma270 Topology
open scoped ContDiff Topology
namespace Input2ConeComparison

theorem test_local {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ → E} (h : BandTest u) {v : ℝ → F}
    (hZ : ∀ b, u b=0 → v b=0) (hv : ContDiffOn ℝ ∞ v band) : BandTest v := by
  have hS : tsupport v ⊆ tsupport u :=
    closure_mono (fun b hb hu => hb (hZ b hu))
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hS.trans h.2⟩
  intro b
  by_cases hb : b ∈ band
  · exact hv.contDiffAt (isOpen_Ioo.mem_nhds hb)
  · have h0 : v =ᶠ[𝓝 b] 0 := not_mem_tsupport_iff_eventuallyEq.mp (fun he => hb (h.2 (hS he)))
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (0:F)) b).congr_of_eventuallyEq h0

theorem test_clm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ → E} (hu : BandTest u)
    (T : E →L[ℝ] F) : BandTest (T ∘ u) :=
  test_local hu (fun b hb => by simp [hb]) ((T.contDiff.comp hu.1).contDiffOn)

theorem test_two {u : ℝ → Two} (hu : BandTest u) : BandTest (twoEmbed ∘ u) := by
  have e : twoEmbed = embedding := funext (fun x => (embedding_apply x).symm)
  rw [e]
  exact test_clm hu (embedding.restrictScalars ℝ)

theorem test_four {u : ℝ → Four} (hu : BandTest u) : BandTest (fourEmbed ∘ u) := by
  have e : fourEmbed = fourCLM := funext (fun x => (fourCLM_apply x).symm)
  rw [e]
  exact test_clm hu (fourCLM.restrictScalars ℝ)

theorem test_star {u : ℝ → CValue} (hu : BandTest u) : BandTest (starFibre ∘ u) :=
  test_clm hu starCLM

theorem test_neg {u : ℝ → CValue} (hu : BandTest u) : BandTest (-u) :=
  test_local hu (fun b hb => by simp [hb]) hu.1.neg.contDiffOn

theorem test_add {u v : ℝ → CValue} (hu : BandTest u) (hv : BandTest v) : BandTest (u+v) :=
  ⟨hu.1.add hv.1, tsupport_add.trans (Set.union_subset hu.2 hv.2)⟩

theorem test_gamma {u : ℝ → CValue} (hu : BandTest u) : BandTest (movingGamma u) := by
  apply test_local hu
  · intro b hb
    simp [movingGamma,gamma_rep,hb]
  · change ContDiffOn ℝ ∞ (fun b => Input2ActualRadialClifford268.radialGamma ![rho b,0,b] (u b)) band
    simp only [gamma_rep]
    have hr : ContDiffOn ℝ ∞ rho band := by
      apply ContDiffOn.sqrt (contDiffOn_const.sub (contDiffOn_id.pow 2))
      intro b hb
      change 1-b^2≠0
      exact (show 0<1-b^2 by nlinarith [hb.1,hb.2]).ne'
    exact (hr.smul (((principalCLM 0).contDiff.comp hu.1).contDiffOn)).add
      (contDiffOn_id.smul (((principalCLM 2).contDiff.comp hu.1).contDiffOn))

theorem test_readTwo {u : ℝ → CValue} (hu : BandTest u) : BandTest (readTwo ∘ u) := by
  apply test_local hu
  · intro b hb
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [readTwo,hb]
  · apply ContDiff.contDiffOn
    apply (contDiff_piLp 2).mpr
    intro i
    have h (j : Fin 8 × Fin 3) := (contDiff_piLp 2).mp hu.1 j
    fin_cases i <;> simp [readTwo,div_eq_mul_inv] 
    all_goals repeat' first | exact h _ | exact contDiff_const | apply ContDiff.mul | apply ContDiff.add | apply ContDiff.sub

theorem test_readFour {u : ℝ → CValue} (hu : BandTest u) : BandTest (readFour ∘ u) := by
  apply test_local hu
  · intro b hb
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [readFour,hb]
  · apply ContDiff.contDiffOn
    apply (contDiff_piLp 2).mpr
    intro i
    have h (j : Fin 8 × Fin 3) := (contDiff_piLp 2).mp hu.1 j
    fin_cases i <;> simp [readFour,div_eq_mul_inv] 
    all_goals repeat' first | exact h _ | exact contDiff_const | apply ContDiff.mul | apply ContDiff.add | apply ContDiff.sub | apply ContDiff.neg

end Input2ConeComparison
#print axioms Input2ConeComparison.test_gamma
