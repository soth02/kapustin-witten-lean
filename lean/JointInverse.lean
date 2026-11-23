import SmallBendGeometry
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace KWTargetJointInverse
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget
open Filter Set
open scoped Topology ContDiff

private def triangular {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : P × E →L[ℝ] E) (B : E ≃L[ℝ] E)
    (hB : ∀ v, L (0,v)=B v) : (P × E) ≃L[ℝ] (P × E) where
  toFun z := (z.1,L z)
  invFun z := (z.1,B.symm (z.2-L (z.1,0)))
  left_inv z := by
    apply Prod.ext
    · rfl
    · have h : L z = L (z.1,0)+B z.2 := by
        rw [←hB,←map_add]; simp
      simp [h]
  right_inv z := by
    apply Prod.ext
    · rfl
    · have h : L (z.1,B.symm (z.2-L (z.1,0))) =
          L (z.1,0)+L (0,B.symm (z.2-L (z.1,0))) := by
        rw [←map_add]; simp
      change L (z.1,B.symm (z.2-L (z.1,0))) = z.2
      rw [h,hB,B.apply_symm_apply]
      abel
  map_add' x y := by simp
  map_smul' c x := by simp
  continuous_toFun := continuous_fst.prodMk L.continuous
  continuous_invFun := continuous_fst.prodMk
    (B.symm.continuous.comp (continuous_snd.sub
      (L.continuous.comp (continuous_fst.prodMk continuous_const))))

theorem joint_collar_smooth (d : Data) (hd : ValidData d) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => collarMap d z.1 z.2) := by
  have hb : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => boundaryPoint z.2) := by
    apply contDiff_pi.mpr
    intro i; fin_cases i
    · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point => z.2 0)
      exact (contDiff_apply ℝ ℝ 0).comp contDiff_snd
    · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point => z.2 1)
      exact (contDiff_apply ℝ ℝ 1).comp contDiff_snd
    · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point => z.2 2)
      exact (contDiff_apply ℝ ℝ 2).comp contDiff_snd
  have h := (KWTargetBentSmoothness.joint_psi_smooth d hd).comp
    (contDiff_fst.prodMk hb)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point => psi d z.1 (boundaryPoint z.2) 0)
    exact (contDiff_apply ℝ ℝ 0).comp h
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point => psi d z.1 (boundaryPoint z.2) 1)
    exact (contDiff_apply ℝ ℝ 1).comp h
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point => psi d z.1 (boundaryPoint z.2) 2)
    exact (contDiff_apply ℝ ℝ 2).comp h
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point => z.2 3)
    exact (contDiff_apply ℝ ℝ 3).comp contDiff_snd

theorem small_joint_inverse (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ p : Point, ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun z : Amplitude × Point => Function.invFun (collarMap d z.1) z.2) (s,p) := by
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨rd,hrd,hdiff⟩ := KWTargetBentDifferential.small_differentials d hd
  let rho := min rg rd
  have hr : 0 < rho := lt_min hrg hrd
  refine ⟨rho,hr,?_⟩
  intro s hs p
  have hsG := hg s (hs.trans_le (min_le_left _ _))
  have hsD := hdiff s (hs.trans_le (min_le_right _ _))
  let q := Function.invFun (collarMap d s) p
  have hqp : collarMap d s q=p := Function.rightInverse_invFun hsG.1.1.surjective p
  let F : Amplitude × Point → Point := fun z => collarMap d z.1 z.2
  let G : Amplitude × Point → Amplitude × Point :=
    fun z => (z.1,Function.invFun (collarMap d z.1) z.2)
  let K : Amplitude × Point → Amplitude × Point := fun z => (z.1,F z)
  have hF : ContDiff ℝ (∞ : WithTop ℕ∞) F := joint_collar_smooth d hd
  have hK : ContDiff ℝ (∞ : WithTop ℕ∞) K := contDiff_fst.prodMk hF
  let L := fderiv ℝ F (s,q)
  obtain ⟨B,hB⟩ := hsD.1 q
  have hcomp : HasFDerivAt (collarMap d s)
      (L.comp (ContinuousLinearMap.inr ℝ Amplitude Point)) q := by
    exact (hF.differentiable (by simp) (s,q)).hasFDerivAt.comp q
      ((hasFDerivAt_const s q).prodMk (hasFDerivAt_id q))
  have hv (v : Point) : L (0,v)=B v := by
    have he := hcomp.unique hB
    exact congrArg (fun f : Point →L[ℝ] Point => f v) he
  let e := triangular L B hv
  have hDK : HasFDerivAt K e.toContinuousLinearMap (s,q) := by
    exact hasFDerivAt_fst.prodMk (hF.differentiable (by simp) (s,q)).hasFDerivAt
  have hnorm : Continuous (fun z : Amplitude × Point => amplitudeSize z.1) := by
    unfold amplitudeSize
    exact (((continuous_apply 0).comp continuous_fst).abs).add
      (((continuous_apply 1).comp continuous_fst).abs)
  have hleft : ∀ᶠ z in 𝓝 (s,q), G (K z)=z := by
    filter_upwards [((isOpen_lt hnorm continuous_const).mem_nhds hs)] with z hz
    have hgz := hg z.1 (hz.trans_le (min_le_left _ _))
    apply Prod.ext
    · rfl
    · exact Function.leftInverse_invFun hgz.1.1.injective z.2
  have hKa := hK.contDiffAt (x := (s,q))
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have heq := (hKa.hasStrictFDerivAt' hDK hn).localInverse_unique hleft
  have hGi : ContDiffAt ℝ (∞ : WithTop ℕ∞) G (K (s,q)) :=
    (hKa.to_localInverse hDK hn).congr_of_eventuallyEq heq
  have hfinal := contDiffAt_snd.comp (K (s,q)) hGi
  simpa only [K,F,G,hqp] using hfinal

end KWTargetJointInverse
