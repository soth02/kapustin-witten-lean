import Input2PhysicalPotentialLinearity
import Input2OrdinaryPhaseAlgebra139
import Input2ChargeOnePotentialClifford269
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol KWA3StaticTimeSplit
open Input2OrdinaryPhaseAlgebra139 KWPairPrincipal314 KWSzaHtail258
open Input2ChargeOnePotentialClifford269
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery
theorem linearC_phase (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (A P a b : Fields) (i j : Fin 4) :
    KWOperatorConjugation.linearC (rotF c s A) (rotF c s P) (rotF c s a) (rotF c s b) 0 i j =
      rotV c s (KWOperatorConjugation.linearC A P a b 0 i j) := by
  simp only [KWOperatorConjugation.linearC, KWOperatorConjugation.cov,Pi.zero_apply,zero_add, rotF, rotV_bracket c s hcs, rotV_sub,
    rotV_zero]

theorem linearB_phase (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (A P a b : Fields) :
    KWOperatorConjugation.linearB (rotF c s A) (rotF c s P) (rotF c s a) (rotF c s b) 0 =
      fun i j => rotV c s (KWOperatorConjugation.linearB A P a b 0 i j) := by
  funext i j
  simp only [KWOperatorConjugation.linearB, KWOperatorConjugation.cov,Pi.zero_apply,zero_add, rotF, rotV_bracket c s hcs, rotV_sub,
    rotV_add, rotV_zero]

theorem linearQ_phase (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (A P a b : Fields) (i j : Fin 4) :
    KWOperatorConjugation.linearQ (rotF c s A) (rotF c s P) (rotF c s a) (rotF c s b) 0 0 i j =
      rotV c s (KWOperatorConjugation.linearQ A P a b 0 0 i j) := by
  simp only [KWOperatorConjugation.linearQ, linearC_phase c s hcs, linearB_phase c s hcs, hodge_rot,
    rotV_add]

theorem linearG_phase (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (A P a b : Fields) :
    KWOperatorConjugation.linearG (rotF c s A) (rotF c s P) (rotF c s a) (rotF c s b) 0 =
      rotV c s (KWOperatorConjugation.linearG A P a b 0) := by
  simp only [KWOperatorConjugation.linearG, KWOperatorConjugation.cov,Pi.zero_apply,zero_add, rotF, rotV_bracket c s hcs, rotV_add,
    rotV_neg, rotV_zero]

theorem gaugeS_phase (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (A P a b : Fields) :
    KWOperatorConjugation.gaugeS (rotF c s A) (rotF c s P) (rotF c s a) (rotF c s b) 0 =
      rotV c s (KWOperatorConjugation.gaugeS A P a b 0) := by
  simp only [KWOperatorConjugation.gaugeS, KWOperatorConjugation.cov,Pi.zero_apply,zero_add, rotF, rotV_bracket c s hcs, rotV_add,
    rotV_zero]

/-- All eight literal rows (q01..q23, gauge g, gauge S) are colour covariant. -/
theorem orderedRows_phase (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (A P a b : Fields) :
    KWPrincipalSymbol.orderedRows (rotF c s A) (rotF c s P) (rotF c s a) (rotF c s b) 0 0 =
      fun r => rotV c s (KWPrincipalSymbol.orderedRows A P a b 0 0 r) := by
  funext r
  fin_cases r
  exacts [linearQ_phase c s hcs A P a b 0 1, linearQ_phase c s hcs A P a b 0 2,
    linearQ_phase c s hcs A P a b 0 3, linearQ_phase c s hcs A P a b 1 2,
    linearQ_phase c s hcs A P a b 1 3, linearQ_phase c s hcs A P a b 2 3,
    linearG_phase c s hcs A P a b, gaugeS_phase c s hcs A P a b]


theorem physical_rotation (c s : ℝ) (hp : c^2+s^2=1) (A P : Fields) (v : CValue) :
    coefficientMap (rotF c s A,rotF c s P) (Rc c s v)=Rc c s (coefficientMap (A,P) v) := by
  change Cm (rotF c s A) (rotF c s P) (Rc c s v)=Rc c s (Cm A P v)
  unfold Cm
  rw [reSlots_R,imSlots_R,valA_rot,valB_rot,valA_rot,valB_rot,
    orderedRows_phase c s hp,orderedRows_phase c s hp,normalize_rot,normalize_rot]
  exact complexify_rot c s _ _

theorem charge_rotation (c : ℝ) (hc : c^2=1) (n : Fin 3→ℝ) (g h p q : ℝ) (v : CValue) :
    complexPot n g h (c*p) (c*q) (Rc c 0 v)=Rc c 0 (complexPot n g h p q v) := by
  have hA : rotF c 0 (staticA ![n 0,n 1,g])=staticA ![n 0,n 1,g] := by
    funext i j;fin_cases i <;> fin_cases j <;> simp [rotF,rotV,staticA]
  have hP : rotF c 0 (staticPhi h p q ![n 0,n 1,g])=staticPhi h (c*p) (c*q) ![n 0,n 1,g] := by
    funext i j;fin_cases i <;> fin_cases j <;> simp [rotF,rotV,staticPhi] <;> ring
  have e := physical_rotation c 0 (by simpa using hc) (staticA ![n 0,n 1,g]) (staticPhi h p q ![n 0,n 1,g]) v
  rw [hA,hP] at e
  exact e
end Input2KnotRecovery
