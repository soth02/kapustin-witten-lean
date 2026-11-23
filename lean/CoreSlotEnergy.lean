import ReverseCoreInterface

/-! # Packet 023: slot energies of an actual core point (integrability first, then the slot bridge)

* `integrable_angularOutput_sq`: the squared fibre norm of the actual angular output is `σplus`-integrable, from the
  accepted `L²` representative (`L2.integrable_inner` + `angularRep_represents`), before any integral is distributed;
* `integrable_derivPart_sq`, `integrable_hardyPart_sq`: each slot block is integrable, by domination
  (`derivPart_norm_sq_le`, `hardyPart_norm_sq_le`) and continuity of the finite coordinate projections;
* **`A_normsq_split`**: `‖A (corePoint hv hr)‖² = Egrad v r + Ehardy v r` — the required slot bridge, with the real
  `L²`-sum norm on `AngularL2` (never a finite Pi supremum norm). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWReverseCore

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWAngularCoreUnique KWCRadialInterface KWCRadialQuadratic KWCRadialEstimate
open KWAngularCoreSymmetry KWAngularCoreEnergy
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. Continuity of the slot blocks in the fibre -/

theorem continuous_derivPart (j : Fin 3) : Continuous (fun y : AngularValue => derivPart y j) := by
  unfold derivPart
  exact (PiLp.continuous_equiv_symm 2 (fun _ : Slot => ℝ)).comp
    (continuous_pi fun s : Slot => continuous_apply (Sum.inl (s, j)))

theorem continuous_hardyPart : Continuous (fun y : AngularValue => hardyPart y) := by
  unfold hardyPart
  exact (PiLp.continuous_equiv_symm 2 (fun _ : Slot => ℝ)).comp
    (continuous_pi fun s : Slot => continuous_apply (Sum.inr s))

/-! ## 2. Integrability from the accepted representative -/

theorem integrable_angularOutput_sq {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 => ‖angularOutput v r u‖ ^ 2) σplus := by
  have h0 : Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪(A (corePoint hv hr)) u, (A (corePoint hv hr)) u⟫_ℝ) σplus :=
    L2.integrable_inner _ _
  refine h0.congr ?_
  filter_upwards [angularRep_represents hv r] with u hu
  show ⟪A (corePoint hv hr) u, A (corePoint hv hr) u⟫_ℝ = _
  rw [A_corePoint]
  show ⟪angularRep hv r u, angularRep hv r u⟫_ℝ = _
  rw [hu, real_inner_self_eq_norm_sq]

/-- The squared `AngularL2` norm of the actual angular projection is the `σplus` integral of the fibre norm. -/
theorem A_normsq_eq_integral {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    ‖A (corePoint hv hr)‖ ^ 2 = ∫ u : sphere (0 : E3) 1, ‖angularOutput v r u‖ ^ 2 ∂σplus := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [angularRep_represents hv r] with u hu
  show ⟪A (corePoint hv hr) u, A (corePoint hv hr) u⟫_ℝ = _
  rw [A_corePoint]
  show ⟪angularRep hv r u, angularRep hv r u⟫_ℝ = _
  rw [hu, real_inner_self_eq_norm_sq]

theorem integrable_derivPart_sq {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) (j : Fin 3) :
    Integrable (fun u : sphere (0 : E3) 1 => ‖derivPart (angularOutput v r u) j‖ ^ 2) σplus := by
  refine (integrable_angularOutput_sq hv hr).mono' ?_ ?_
  · exact ((continuous_norm.comp (continuous_derivPart j)).pow 2).comp_aestronglyMeasurable
      (angularOutput_memLp hv r).1
  · refine ae_of_all _ fun u => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact derivPart_norm_sq_le _ j

theorem integrable_hardyPart_sq {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 => ‖hardyPart (angularOutput v r u)‖ ^ 2) σplus := by
  refine (integrable_angularOutput_sq hv hr).mono' ?_ ?_
  · exact ((continuous_norm.comp continuous_hardyPart).pow 2).comp_aestronglyMeasurable
      (angularOutput_memLp hv r).1
  · refine ae_of_all _ fun u => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hardyPart_norm_sq_le _

theorem integrable_gradSum {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 => ∑ j : Fin 3, ‖derivPart (angularOutput v r u) j‖ ^ 2) σplus :=
  integrable_finset_sum _ fun j _ => integrable_derivPart_sq hv hr j

/-! ## 3. The slot bridge -/

/-- **Slot bridge**: `‖A (corePoint hv hr)‖² = Egrad + Ehardy`, integrals distributed only after integrability. -/
theorem A_normsq_split {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    ‖A (corePoint hv hr)‖ ^ 2 = Egrad v r + Ehardy v r := by
  rw [A_normsq_eq_integral hv hr, Egrad, Ehardy,
    ← integral_add (integrable_gradSum hv hr) (integrable_hardyPart_sq hv hr)]
  exact integral_congr_ae (ae_of_all _ fun u => angularValue_norm_sq_split _)

theorem Egrad_nonneg (v : SliceCorrection) (r : ℝ) : 0 ≤ Egrad v r :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem Ehardy_nonneg (v : SliceCorrection) (r : ℝ) : 0 ≤ Ehardy v r :=
  integral_nonneg fun _ => sq_nonneg _

/-- Hardy energy as the height-weighted value energy (pointwise `hardyPart_norm_sq_core`). -/
theorem Ehardy_eq (v : SliceCorrection) (r : ℝ) :
    Ehardy v r = ∫ u : sphere (0 : E3) 1, ‖valueOutput v r u‖ ^ 2 / ((u : E3) 2) ^ 2 ∂σplus := by
  unfold Ehardy
  exact integral_congr_ae (ae_of_all _ fun u => hardyPart_norm_sq_core v r u)

end KWReverseCore

#print axioms KWReverseCore.A_normsq_split
#print axioms KWReverseCore.integrable_derivPart_sq
#print axioms KWReverseCore.Ehardy_eq
