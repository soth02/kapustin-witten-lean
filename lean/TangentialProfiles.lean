import HemispherePairingInterface

/-! # Packet 020, Helper A: measurability and `L²` representation of the tangential-slot profiles

`tangentialSlotLp (angularRep hv R) t` is the frozen finite `Lp` sum; its a.e. representative is
computed termwise (`Lp.coeFn_add`, `Lp.coeFn_smul`, `dirMulLp_ae_eq`, `derivSlot_angularRep_ae`) and
closed with the frozen fibre identity `gammaFiber_tangential_slot`. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWShellAngularPairing

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- A.e. representative of a finite `Lp` sum, given a.e. representatives of the terms. -/
theorem coeFn_sum_ae_of_forall {ι : Type*} (s : Finset ι) (F : ι → Lp ℝ 2 σplus)
    (G : ι → sphere (0 : E3) 1 → ℝ)
    (h : ∀ i ∈ s, (F i : sphere (0 : E3) 1 → ℝ) =ᵐ[σplus] G i) :
    ((∑ i ∈ s, F i : Lp ℝ 2 σplus) : sphere (0 : E3) 1 → ℝ) =ᵐ[σplus]
      fun u : sphere (0 : E3) 1 => ∑ i ∈ s, G i u := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 σplus] with u hu
    exact hu
  | insert a s ha ih =>
    have ih' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih', h a (Finset.mem_insert_self a s)]
      with u h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]

theorem tangentialProfile_measurable {v : SliceCorrection} (hv : SliceCore v) (R : ℝ) (t : Slot) :
    Measurable (tangentialProfile v R t) := by
  have hfun : tangentialProfile v R t = fun u : sphere (0 : E3) 1 => ∑ k : Fin 3, ∑ j : Fin 3, ∑ f : FormSlot,
      Mmat k j (formIdx (t.1, t.2.1)) (formIdx f)
        * ((u : E3) k * angularOutput v R u (Sum.inl ((f.1, f.2, t.2.2), j))) := by
    funext u
    exact gammaFiber_tangential_slot v R u t
  rw [hfun]
  refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun f _ => ?_
  exact ((dirCoord_continuous k).measurable.mul
    (derivProfile_measurable hv R (f.1, f.2, t.2.2) j)).const_mul _

theorem tangentialSlotLp_represents {v : SliceCorrection} (hv : SliceCore v) (R : ℝ) (t : Slot) :
    (tangentialSlotLp (angularRep hv R) t : sphere (0 : E3) 1 → ℝ) =ᵐ[σplus]
      tangentialProfile v R t := by
  have hterm : ∀ (k j : Fin 3) (f : FormSlot),
      ((Mmat k j (formIdx (t.1, t.2.1)) (formIdx f)
          • dirMulLp k (derivSlot (f.1, f.2, t.2.2) j (angularRep hv R)) : Lp ℝ 2 σplus) :
            sphere (0 : E3) 1 → ℝ)
        =ᵐ[σplus] fun u : sphere (0 : E3) 1 => Mmat k j (formIdx (t.1, t.2.1)) (formIdx f)
            * ((u : E3) k * angularOutput v R u (Sum.inl ((f.1, f.2, t.2.2), j))) := by
    intro k j f
    filter_upwards [Lp.coeFn_smul (Mmat k j (formIdx (t.1, t.2.1)) (formIdx f))
        (dirMulLp k (derivSlot (f.1, f.2, t.2.2) j (angularRep hv R))),
      dirMulLp_ae_eq k (derivSlot (f.1, f.2, t.2.2) j (angularRep hv R)),
      derivSlot_angularRep_ae hv R (f.1, f.2, t.2.2) j] with u h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
  have hj : ∀ (k j : Fin 3),
      ((∑ f : FormSlot, Mmat k j (formIdx (t.1, t.2.1)) (formIdx f)
          • dirMulLp k (derivSlot (f.1, f.2, t.2.2) j (angularRep hv R)) : Lp ℝ 2 σplus) :
            sphere (0 : E3) 1 → ℝ)
        =ᵐ[σplus] fun u : sphere (0 : E3) 1 => ∑ f : FormSlot, Mmat k j (formIdx (t.1, t.2.1)) (formIdx f)
            * ((u : E3) k * angularOutput v R u (Sum.inl ((f.1, f.2, t.2.2), j))) :=
    fun k j => coeFn_sum_ae_of_forall Finset.univ _ _ (fun f _ => hterm k j f)
  have hk : ∀ k : Fin 3,
      ((∑ j : Fin 3, ∑ f : FormSlot, Mmat k j (formIdx (t.1, t.2.1)) (formIdx f)
          • dirMulLp k (derivSlot (f.1, f.2, t.2.2) j (angularRep hv R)) : Lp ℝ 2 σplus) :
            sphere (0 : E3) 1 → ℝ)
        =ᵐ[σplus] fun u : sphere (0 : E3) 1 => ∑ j : Fin 3, ∑ f : FormSlot, Mmat k j (formIdx (t.1, t.2.1)) (formIdx f)
            * ((u : E3) k * angularOutput v R u (Sum.inl ((f.1, f.2, t.2.2), j))) :=
    fun k => coeFn_sum_ae_of_forall Finset.univ _ _ (fun j _ => hj k j)
  have h : ((∑ k : Fin 3, ∑ j : Fin 3, ∑ f : FormSlot, Mmat k j (formIdx (t.1, t.2.1)) (formIdx f)
          • dirMulLp k (derivSlot (f.1, f.2, t.2.2) j (angularRep hv R)) : Lp ℝ 2 σplus) :
            sphere (0 : E3) 1 → ℝ)
        =ᵐ[σplus] fun u : sphere (0 : E3) 1 => ∑ k : Fin 3, ∑ j : Fin 3, ∑ f : FormSlot,
            Mmat k j (formIdx (t.1, t.2.1)) (formIdx f)
              * ((u : E3) k * angularOutput v R u (Sum.inl ((f.1, f.2, t.2.2), j))) :=
    coeFn_sum_ae_of_forall Finset.univ _ _ (fun k _ => hk k)
  refine h.trans (Filter.Eventually.of_forall fun u => ?_)
  rw [tangentialProfile_apply, gammaFiber_tangential_slot]

theorem rep_tangentialSlotLp_ae {v : SliceCorrection} (hv : SliceCore v) (R : ℝ) (t : Slot) :
    rep (tangentialSlotLp (angularRep hv R) t) =ᵐ[σplus] tangentialProfile v R t :=
  (rep_ae_eq _).symm.trans (tangentialSlotLp_represents hv R t)

end KWShellAngularPairing

#print axioms KWShellAngularPairing.tangentialProfile_measurable
#print axioms KWShellAngularPairing.tangentialSlotLp_represents
#print axioms KWShellAngularPairing.rep_tangentialSlotLp_ae
