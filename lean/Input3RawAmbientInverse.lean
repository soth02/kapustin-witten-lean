import Input3PeriodLift
import Input3OriginalSlabInverse
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWHmu396 KWCut443
open MWLitLprimeCLM775 MWLitLprimePhysicalLinearMap772
set_option autoImplicit false
noncomputable section
namespace Input3Period

def zeroX : KWXprimeU1.Xprime ≃ₗ[ℝ] X 0 where
  toFun x := ⟨x.val,x.property⟩
  invFun x := ⟨x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def zeroF : KWFprime255.Fprime ≃ₗ[ℝ] F 0 where
  toFun x := ⟨x.val,x.property⟩
  invFun x := ⟨x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The unique map on the corrected forcing image has an algebraic extension
to all raw sources. Its image consists entirely of the prescribed raw representatives. -/
theorem raw_realization (k : ℕ) (A : F k →ₗ[ℝ] X k) :
    ∃ G : MSource k →ₗ[ℝ] MState k, G.comp (IF k)=(IX k).comp A ∧
      (∀ s, ∃ x : X k, G s=IX k x) ∧
      ∀ T : MSource k →ₗ[ℝ] MState k, T.comp (IF k)=(IX k).comp A → ∀ s∈D k, T s=G s := by
  obtain ⟨P,hP⟩ := (IF k).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (IF_injective k))
  let G := ((IX k).comp A).comp P
  have he : G.comp (IF k)=(IX k).comp A := by
    ext f:1
    exact congrArg ((IX k).comp A) (LinearMap.ext_iff.mp hP f)
  refine ⟨G,he,fun s => ⟨A (P s),rfl⟩,?_⟩
  intro T hT s hs
  obtain ⟨f,rfl⟩ := hs
  exact (LinearMap.ext_iff.mp hT f).trans (LinearMap.ext_iff.mp he f).symm

/-- A single ambient raw map agrees with the original bounded inverse on its exact
forcing image, with the fixed seam/face convention, independently of the input. -/
theorem period_six_ambient : ∃ (K : ℝ) (R : KWFprime255.Fprime →L[ℝ] KWXprimeU1.Xprime)
    (G : MSource 0 →ₗ[ℝ] MState 0), 0≤K ∧
    R.comp Lprime=ContinuousLinearMap.id ℝ KWXprimeU1.Xprime ∧
    Lprime.comp R=ContinuousLinearMap.id ℝ KWFprime255.Fprime ∧
    (∀ f, G (IF 0 (zeroF f))=IX 0 (zeroX (R f)) ∧ LphysPer (R f)=f.val ∧
      T268 0 (G (IF 0 (zeroF f)))=Tq 0 0 (R f).val ∧
      hq 0 0 (R f).val ≤ K*KWFprime255.Nf f ∧ KWXprimeCore292.Nx (R f)≤K*KWFprime255.Nf f) ∧
    ∀ s, G s∈HmuS 0 0 ∧ G s∈HmuS1cut 0 0 := by
  obtain ⟨K,hK,R,_,hN,hL,hR,_,_⟩ := Input3OriginalSlabInverse.inverse
  let A := (zeroX.toLinearMap.comp R.toLinearMap).comp zeroF.symm.toLinearMap
  obtain ⟨G,he,hG,_⟩ := raw_realization 0 A
  refine ⟨K,R,G,hK,hL,hR,?_,?_⟩
  · intro f
    have eg : G (IF 0 (zeroF f))=IX 0 (zeroX (R f)) := LinearMap.ext_iff.mp he (zeroF f)
    refine ⟨eg,?_,?_,(hN f).2,(hN f).1⟩
    · exact congrArg Subtype.val (DFunLike.congr_fun hR f)
    · rw [eg];exact IX_T (zeroX (R f))
  · intro s
    obtain ⟨x,ex⟩ := hG s
    rw [ex];exact ⟨IX_mem ..,IX_cut ..⟩

end Input3Period
