import Input3PeriodPhysicalClass
import Input3StandardPhysicalSymbol
import Input3RawAmbientInverse
open Set KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWHmu396 KWGraph545 KWL0321
open MWLitLprimeCLM775 MWLitLprimePhysicalLinearMap772
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Input3Period

theorem IX_chart_diff (k : ℕ) (x : X k) : DifferentiableOn ℝ (Xchart k x) (Q0box k) :=
  (((xRep_spec x).1.differentiableOn (by simp)).mono (fun _ hp => hp.2)).congr (xRep_spec x).2.2.1.symm

/-- Both full raw arrays, including all faces and horizontal seams, are equal. -/
theorem physical_square (k : ℕ) (x : X k) : PhysLm0 k (IX k x)=IF k (physicalClass k x) := by
  have hD : IX k x∈DomT k := by
    change DifferentiableOn ℝ (T268 k (IX k x)) (Q0box k)
    rw [IX_T];exact IX_chart_diff k x
  funext m
  change PhysLm pstdLin k (IX k x) m=_
  rw [PhysLm_eq pstdLin k hD,IX_T]
  change (if chart k m∈Q0box k then Pstd (corrOf (Xchart k x)) (chart k m) else 0)=
    (if chart k m∈Q0box k then unpack (Fchart k (physicalClass k x) (chart k m)) else 0)
  split_ifs with hm
  · rw [physicalClass_chart k x hm]
    exact Input3RawSymbol.physical_eq _ ((IX_chart_diff k x _ hm).differentiableAt ((Q0box_open k).mem_nhds hm))
  · rfl

/-- Corrected physical operator on the original-subtype generalization for all periods. -/
def L (k : ℕ) : X k →ₗ[ℝ] F k where
  toFun := physicalClass k
  map_add' x z := by
    apply IF_injective k
    rw [←physical_square,map_add,map_add,map_add,physical_square,physical_square]
  map_smul' c x := by
    apply IF_injective k
    rw [←physical_square,map_smul,map_smul,map_smul,physical_square];rfl

theorem L_chart (k : ℕ) (x : X k) :
    EqOn (Fchart k (L k x)) (lphysSlab (Xchart k x)) (Q0box k) := physicalClass_chart k x

theorem L_injective (k : ℕ) : Function.Injective (L k) := by
  intro x z h
  apply Input3AllPeriodSeparation.corrected_injective k
  funext p
  exact (L_chart k x p.property).symm.trans ((congrArg (fun f : F k => Fchart k f p.val) h).trans (L_chart k z p.property))

theorem zero_L (x : KWXprimeU1.Xprime) : L 0 (zeroX x)=zeroF (Lprime x) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Input3AllPeriodSeparation.fmu_eq_of_chart
  intro p hp
  exact (L_chart 0 (zeroX x) hp).trans (lphys_chart x p hp).symm

theorem raw_L_injective (k : ℕ) : Function.Injective ((PhysLm0 k).comp (IX k)) := by
  intro x z h
  apply L_injective k
  apply IF_injective k
  exact (physical_square k x).symm.trans (h.trans (physical_square k z))

/-- All raw forcings of the prescribed period-six image admit an exact solution
for the operator 321 actually used in the final station. -/
theorem period_six_physical : ∃ (R : KWFprime255.Fprime →L[ℝ] KWXprimeU1.Xprime)
    (G : MSource 0 →ₗ[ℝ] MState 0),
    R.comp Lprime=ContinuousLinearMap.id ℝ KWXprimeU1.Xprime ∧ Lprime.comp R=ContinuousLinearMap.id ℝ KWFprime255.Fprime ∧
    (∀ f, G (IF 0 (zeroF f))=IX 0 (zeroX (R f)) ∧ PhysLm0 0 (G (IF 0 (zeroF f)))=IF 0 (zeroF f)) ∧
    ∀ s, G s∈KWCut443.HmuS1cut 0 0 := by
  obtain ⟨_,R,G,_,hL,hR,h,hG⟩ := period_six_ambient
  refine ⟨R,G,hL,hR,fun f => ⟨(h f).1,?_⟩,fun s => (hG s).2⟩
  rw [(h f).1,physical_square]
  change IF 0 (L 0 (zeroX (R f)))=_
  rw [zero_L,show Lprime (R f)=f from DFunLike.congr_fun hR f]

end Input3Period
