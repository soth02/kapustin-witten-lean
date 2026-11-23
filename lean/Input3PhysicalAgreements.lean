import Input3SingleEstimateInverse
open KWTargetPerturbation KWXprimeU1 KWFprime255 KWHmu396 MWLitLprimeCLM775
open MWLitLprimePhysicalLinearMap772
set_option autoImplicit false
noncomputable section
namespace Input3OriginalSlabInverse

theorem physical_agreements {R : Fprime →L[ℝ] Xprime}
    (hL : R.comp Lprime = ContinuousLinearMap.id ℝ Xprime)
    (hR : Lprime.comp R = ContinuousLinearMap.id ℝ Fprime) :
    (∀ f : Fprime, LphysPer (R f)=f.val) ∧
    (∀ (f : Fprime) (u : Xprime), LphysPer u=f.val → u=R f) ∧
    (∀ (Y : Set Fprime) (T : Y → Xprime), (∀ f : Y, LphysPer (T f)=f.val.val) → ∀ f : Y, T f=R f.val) := by
  have right (f : Fprime) : Lprime (R f)=f := DFunLike.congr_fun hR f
  have left (u : Xprime) : R (Lprime u)=u := DFunLike.congr_fun hL u
  have unique (f : Fprime) (u : Xprime) (hu : LphysPer u=f.val) : u=R f := by
    have e : Lprime u=f := Subtype.ext ((lprime_val u).trans hu)
    exact (left u).symm.trans (congrArg R e)
  exact ⟨fun f => (lprime_val (R f)).symm.trans (congrArg Subtype.val (right f)),
    unique,fun Y T H f => unique f (T f) (H f)⟩

end Input3OriginalSlabInverse
