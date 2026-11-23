import Input3CosinePolynomials

open Set MeasureTheory KWTargetPerturbation KWXprimeU1
open Input3PhysicalKernel (pt)
open Input3FiniteForcing (IsFinF forcingChart)
open Input3ModeCommutation (Fchart represented_moment)
open Input3OriginalProjectors (cell Q Label band moment weight)
open Input3FiniteChart (Space)
open Input3FiniteDimg (ProjectionChart)
open MWLitSpModeContract784 (PiFChart modeKernel modeProjFun)
open MWLitLprimeCLM775 (Lprime)
open KWFprime255 (Fprime)
open KWFmu370 (St)
set_option autoImplicit false
noncomputable section
namespace Input3PositiveApprox

def mean (k : Space → ℝ) (U : Point → St) (p : Point) : St :=
  ∫ r in cell, k (Input3PeriodicHolder.horiz p-r) • U (pt r (p 3))

theorem finite_output (P : Label → Xprime →ₗ[ℝ] Xprime) (hP : ProjectionChart P)
    (F : Label → Fprime →ₗ[ℝ] Fprime) (hF : PiFChart F) (S : Finset Label) (g : Label → Fprime) :
    IsFinF (∑ n∈S, F n (g n)) := by
  obtain ⟨u,⟨R,hR⟩,hu⟩ := Input3FiniteForcing.finite_sum_solve P hP F hF S g
  let f := ∑ n∈S, F n (g n)
  have H := congrArg (fun x : Xprime => Lprime x) (MWLitL8CshellLeanTwin1192.reconShell1192 P hP u R hR)
  change Lprime u = Lprime (∑ n∈R, P n u) at H
  rw [map_sum] at H
  have hc := Input3ModeCommutation.commutes P hP F hF
  have e : f = ∑ n∈R, F n f := by
    rw [←show Lprime u=f from hu]
    exact H.trans (Finset.sum_congr rfl (fun n _ => hc n u))
  refine ⟨R,fun p hp => ?_⟩
  have he := congrArg (fun v : Fprime => forcingChart v p) e
  change forcingChart f p=∑ n∈R,modeProjFun n (Fchart f) p
  change forcingChart f p = forcingChart (∑ n∈R,F n f) p at he
  refine he.trans ?_
  rw [map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  exact fun n _ => hF n f p hp

theorem realize {k : Space → ℝ} (hk : k∈polys) (f : Fprime) (U : Point → St)
    (hU : EqOn U (Fchart f) Q) (hc : ContinuousOn U KWMW272.Slab) :
    ∃ b : Fprime, IsFinF b ∧ EqOn (Fchart b) (mean k U) Q := by
  obtain ⟨P,F,hP,hF,_,_⟩ := Input3ModeCommutation.exists_commuting_projectors
  obtain ⟨S,c,he⟩ := expansion hk
  let b := ∑ n∈S, F n ((216*c n) • f)
  refine ⟨b,finite_output P hP F hF S (fun n => (216*c n) • f),fun p hp => ?_⟩
  let x := Input3PeriodicHolder.horiz p
  let B (n : Label) (r : Space) := weight n x r • U (pt r (p 3))
  have hi (n : Label) : IntegrableOn (B n) cell := Input3OriginalProjectors.slice_int n x U hc hp.2
  have hsum : mean k U p = ∑ n∈S,c n • ∫ r in cell, B n r := by
    unfold mean
    simp_rw [he,Finset.sum_smul,mul_smul]
    change (∫ r in cell, ∑ n∈S,c n • B n r) = _
    have hints (n : Label) : IntegrableOn (fun r => c n • B n r) cell := (hi n).smul (c n)
    rw [integral_finset_sum S (fun n _ => hints n)]
    simp only [integral_smul]
  change forcingChart (∑ n∈S,F n ((216*c n) • f)) p = _
  simp only [map_sum,Finset.sum_apply,hsum,map_smul,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro n _
  have ef : Fchart (F n f) p = moment n x U (p 3) :=
    (hF n f p hp).trans (represented_moment n hU p hp.2)
  change (216*c n) • Fchart (F n f) p = c n • ∫ r in cell,B n r
  rw [ef,moment,smul_smul]
  congr 1
  ring

end Input3PositiveApprox
