import Input3TangentIntegration

open KWTargetPerturbation KWXprimeU1 MeasureTheory Set
open Input3FiniteChart (Space angle)
open Input3PhysicalKernel (pt pt_height pt_slab)
open Input3OriginalProjectors
open KWFmu370 (St)
open MWLitSpModeContract784 (xi phase)
set_option autoImplicit false
noncomputable section
namespace Input3ModeCommutation

theorem candidate_slot {n : Label} {t : Space} (hl : SampleLaw n t) (U : Point → St)
    (hc : ContDiffOn ℝ 1 U KWMW272.Slab) (hp : KWGraph545.PeriodicInterior 0 U)
    {C : ℝ} (hD : KWFprime255.RhoBound C (RhoD U 3)) (p : Point) (hs : p 3 ∈ band) (i : Fin 4) :
    slot (candidate n t U) i p = moment n (fun j => p j.castSucc) (slot U i) (p 3) := by
  let x : Space := fun j => p j.castSucc
  have jets := weighted_jets n (moment n 0 U) (moment n t U) (moment n 0 (RhoD U 3))
    (moment n t (RhoD U 3)) (p := p) hs (moment_derivative n 0 U hc hD hs) (moment_derivative n t U hc hD hs)
  have E : RhoD (candidate n t U) i p = p 3 • moment n x (slot U i) (p 3) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change RhoD (candidate n t U) 3 p = _
      rw [show RhoD (candidate n t U) 3 p = candidate n t (RhoD U 3) p from jets.1,
        sample_value hl (RhoD U 3) (rho_cont U hc 3) p hs]
      exact weight_height n x (slot U 3) _
    · rw [integral_tangent hl U hc hp x j hs]
      change RhoD (lift n (moment n 0 U) (moment n t U)) j.castSucc p = _
      rw [jets.2 j]
      dsimp only [lift,x,angle,phase]
      module
  change p 3 • slot (candidate n t U) i p = _ at E
  simpa only [inv_smul_smul₀ hs.1.ne'] using congrArg (fun v : St => (p 3)⁻¹ • v) E

theorem moment_map (n : Label) (x : Space) (A : St →ₗ[ℝ] St) (U : Point → St)
    (hc : ContinuousOn U KWMW272.Slab) {s : ℝ} (hs : s ∈ band) :
    moment n x (fun p => A (U p)) s = A (moment n x U s) := by
  let B := A.toContinuousLinearMap
  change moment n x (fun p => B (U p)) s = B (moment n x U s)
  rw [moment,moment,map_smul,← B.integral_comp_comm (slice_int n x U hc hs)]
  simp only [map_smul]

open MWLitLprimePhysicalLinearMap772

theorem moment_physical (n : Label) (x : Space) (U : Point → St)
    (hc : ContDiffOn ℝ 1 U KWMW272.Slab) {s : ℝ} (hs : s ∈ band) :
    moment n x (lphysSlab U) s = (∑ i, Mop i (moment n x (slot U i) s)) +
      s⁻¹ • B1op (moment n x U s) := by
  let A := fun (i : Fin 4) (p : Point) => Mop i (slot U i p)
  let B := fun p : Point => B1op (U p)
  let K := fun (i : Fin 4) (z : Space) => weight n x z • A i (pt z s)
  let V := fun z : Space => weight n x z • B (pt z s)
  have ha (i : Fin 4) : ContinuousOn (A i) KWMW272.Slab :=
    (continuous_lin (Mop i)).comp_continuousOn (slot_cont U hc i)
  have hb : ContinuousOn B KWMW272.Slab := (continuous_lin B1op).comp_continuousOn hc.continuousOn
  have hi (i : Fin 4) : IntegrableOn (K i) cell := slice_int n x (A i) (ha i) hs
  have hsum : IntegrableOn (fun z => ∑ i, K i z) cell := integrable_finset_sum _ (fun i _ => hi i)
  have hB : IntegrableOn (fun z => s⁻¹ • V z) cell := (slice_int n x B hb hs).smul s⁻¹
  have hj (z : Space) : weight n x z • lphysSlab U (pt z s) = (∑ i, K i z) + s⁻¹ • V z := by
    rw [lphysSlab,Jop_apply,pt_height,smul_add,Finset.smul_sum,smul_comm (weight n x z) s⁻¹]
    rfl
  have iA (i : Fin 4) : (1/216:ℝ) • (∫ z in cell, K i z) = Mop i (moment n x (slot U i) s) :=
    moment_map n x (Mop i) (slot U i) (slot_cont U hc i) hs
  have iB : (1/216:ℝ) • (∫ z in cell, V z) = B1op (moment n x U s) :=
    moment_map n x B1op U hc.continuousOn hs
  change (1/216:ℝ) • (∫ z in cell, weight n x z • lphysSlab U (pt z s)) = _
  simp_rw [hj]
  rw [integral_add hsum hB,integral_finset_sum _ (fun i _ => hi i),integral_smul,smul_add,Finset.smul_sum,
    smul_comm (1/216:ℝ) s⁻¹,iB]
  exact congrArg (fun v : St => v + s⁻¹ • B1op (moment n x U s)) (Finset.sum_congr rfl (fun i _ => iA i))

theorem physical_slab {n : Label} {t : Space} (hl : SampleLaw n t) (U : Point → St)
    (hc : ContDiffOn ℝ 1 U KWMW272.Slab) (hp : KWGraph545.PeriodicInterior 0 U)
    {C : ℝ} (hD : KWFprime255.RhoBound C (RhoD U 3)) (p : Point) (hs : p 3 ∈ band) :
    lphysSlab (candidate n t U) p = moment n (fun j => p j.castSucc) (lphysSlab U) (p 3) := by
  rw [moment_physical n _ U hc hs]
  change Jop ((∑ i, Mop i (slot (candidate n t U) i p)) + (p 3)⁻¹ • B1op (candidate n t U p)) = _
  rw [Jop_apply,sample_value hl U hc.continuousOn p hs]
  exact congrArg (fun v : St => v + (p 3)⁻¹ • B1op (moment n (fun j => p j.castSucc) U (p 3)))
    (Finset.sum_congr rfl (fun i _ => congrArg (Mop i) (candidate_slot hl U hc hp hD p hs i)))

end Input3ModeCommutation
