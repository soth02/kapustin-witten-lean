import Input3AllPeriodPhysicalOperator
import HordSameMapAlgebra869
open Set KWTargetPerturbation KWMW268 KWMW272 KWOneSided419 KWCut443 KWL0321 HordSameMapAlgebra869
open MWLitLprimeCLM775
set_option autoImplicit false
noncomputable section
namespace Input3Period

/-- A section on the entire image can agree with prescribed inverse values on an
injectively solved subspace. All spaces here are algebraic real vector spaces. -/
theorem compatible_section {V W Y : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Y] [Module ℝ Y] (A : V →ₗ[ℝ] W) (I : Y →ₗ[ℝ] V)
    (hI : Function.Injective (A.comp I)) :
    ∃ S : W →ₗ[ℝ] V, (∀ v, A (S (A v))=A v) ∧ ∀ y, S (A (I y))=I y := by
  let E := LinearMap.range A
  let B := A.rangeRestrict
  have hB : Function.Surjective B := by
    intro w
    obtain ⟨v,hv⟩ := w.property
    exact ⟨v,Subtype.ext hv⟩
  obtain ⟨U,hU⟩ := B.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hB)
  obtain ⟨P,hP⟩ := E.subtype.exists_leftInverse_of_injective E.ker_subtype
  let T := U.comp P
  have hT (v : V) : A (T (A v))=A v := by
    have eP : P (A v)=B v := LinearMap.ext_iff.mp hP (B v)
    change A (U (P (A v)))=A v
    rw [eP]
    exact congrArg Subtype.val (LinearMap.ext_iff.mp hU (B v))
  let J := A.comp I
  obtain ⟨Q,hQ⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hI)
  let S := T+(I-T.comp J).comp Q
  have hs (w : W) : S w=T w+(I (Q w)-T (A (I (Q w)))) := rfl
  refine ⟨S,?_,?_⟩
  · intro v;rw [hs,map_add,map_sub,hT,hT,sub_self,add_zero]
  · intro y
    have eq : Q (A (I y))=y := LinearMap.ext_iff.mp hQ y
    rw [hs,eq];abel

/-- One operator is fixed before all energy sources. It obeys the actual 443
residual clause and agrees with every corrected solution at its full raw source. -/
theorem energy_inverse (k : ℕ) {lam : ℝ} (hlam : lam ≤ -(1/2:ℝ)) :
    ∃ G : MSource k →ₗ[ℝ] MState k, MWClause1 k G lam ∧
      (∀ s, G s∈XlamS1 k lam) ∧ ∀ x : X k, G (IF k (L k x))=IX k x := by
  let E := xlamSubmodule k lam
  let I : X k →ₗ[ℝ] E := (IX k).codRestrict E (fun x => IX_energy k x hlam)
  let A := (PhysLm0 k).comp E.subtype
  have hi : Function.Injective (A.comp I) := raw_L_injective k
  obtain ⟨S,hS,hs⟩ := compatible_section A I hi
  let G := E.subtype.comp S
  have hG (s : MSource k) : G s∈XlamS1 k lam := (S s).property
  refine ⟨G,(mwClause1_iff_preserve_and_rightInverse k lam G).mpr ⟨fun u _ => hG _,?_⟩,hG,?_⟩
  · intro u hu;exact hS ⟨u,hu⟩
  · intro x
    rw [show IF k (L k x)=PhysLm0 k (IX k x) from (physical_square k x).symm]
    exact congrArg Subtype.val (hs x)

/-- At period six the same operator obeys MWClause1 on every energy state and
returns the original 775 inverse on every corrected forcing. -/
theorem full_period_six_energy {lam : ℝ} (hlam : lam ≤ -(1/2:ℝ)) :
    ∃ (R : KWFprime255.Fprime →L[ℝ] KWXprimeU1.Xprime) (G : MSource 0 →ₗ[ℝ] MState 0),
      R.comp Lprime=ContinuousLinearMap.id ℝ KWXprimeU1.Xprime ∧ Lprime.comp R=ContinuousLinearMap.id ℝ KWFprime255.Fprime ∧
      MWClause1 0 G lam ∧ (∀ s, G s∈XlamS1 0 lam) ∧
      ∀ f, G (IF 0 (zeroF f))=IX 0 (zeroX (R f)) ∧ PhysLm0 0 (G (IF 0 (zeroF f)))=IF 0 (zeroF f) := by
  obtain ⟨_,_,R,_,_,hL,hR,_,_⟩ := Input3OriginalSlabInverse.inverse
  obtain ⟨G,hMW,hGE,hGX⟩ := energy_inverse 0 hlam
  refine ⟨R,G,hL,hR,hMW,hGE,?_⟩
  intro f
  have he : L 0 (zeroX (R f))=zeroF f := (zero_L (R f)).trans (congrArg zeroF (DFunLike.congr_fun hR f))
  have hx := hGX (zeroX (R f))
  rw [he] at hx
  exact ⟨hx,hx ▸ (physical_square 0 (zeroX (R f))).trans (congrArg (IF 0) he)⟩

end Input3Period
