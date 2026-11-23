import JointCurveSmooth

/-! # Packet 012: one physical radial curve in the completed graph, with its energy

The frozen interface supplies `jointCurve hv : ℝ → G` (`G = ↥closedGraph`, maximum product norm) with
`J (jointCurve hv r) = valueRep hv r` and `A (jointCurve hv r) = angularRep hv r` by `rfl` on every real
radius, and helper A's module supplies its `C^∞` smoothness in `G` through the closed-subspace lemma
`contDiff_restrictCurve` (derivative membership `deriv_mem_of_isClosed` proved, then instantiated on the
actual `closedGraph`).  This module closes, on that **same curve**:

1. `CoreField (jointCurve hv)`: smoothness (helper A), compact support and `tsupport ⊆ Ioi 0` from the
   accepted positive compact radial localization (`core_radial_localization`, `0 < c`);
2. commutation of the restricted projections with differentiation: `J (deriv (jointCurve hv) r)` is the
   literal derivative of the accepted value curve, hence the accepted `radialRep hv r`, and likewise for `A`;
3. `RadialDerivativeMatch J (jointCurve hv) v` from the accepted `deriv_valueRep_ae` (not reproved);
4. `JointAdmissionSpec G J A` with witness `jointCurve hv`;
5. the physical left-hand energy bridge on this curve, from the accepted `physical_energy_carrier`,
   the accepted product-measure integrability `radialEnergy_integrable` (Fubini on the literal
   `coneProd = (volume.restrict (Ioi 0)).prod σplus`) and `radialOutput_norm_sq`; integrability of both
   radial integrands is proved before the real integral is split;
6. the combined capstone `joint_admission_capstone`, whose single existential witness carries all five
   conclusions.

No operator `B`, `Γ`, symmetry, form or graph estimate, application of `cone_core_estimate`, inverse, KW
existence or ledger promotion is claimed. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularJointAdmission

open MeasureTheory Measure Set Metric Finset Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWPhysPolar KWPhysDeriv KWPhysConeEnergy KWConeFubini KWCSliceJets
open KWCorePolarSupport KWCReview008Completion KWCCoreSupport KWCConeEnergy
open KWRegularityImports KWTargetPerturbation
open KWAngularCarrier KWValueCarrier KWValueSmooth KWAngularSmooth
open KWAngularCoreUnique KWAngularCoreLinear KWAngularClosedGraph
open scoped ContDiff ENNReal Topology InnerProductSpace RealInnerProductSpace

variable {v : SliceCorrection}

/-! ## 1. `CoreField` on the joint curve -/

/-- Off the accepted localization interval the joint curve is the zero element of `G`. -/
theorem jointCurve_eq_zero_of_nmem (hv : SliceCore v) {c d : ℝ}
    (hz : ∀ r : ℝ, r ∉ Icc c d → valueRep hv r = 0 ∧ angularRep hv r = 0) {r : ℝ}
    (hr : r ∉ Icc c d) : jointCurve hv r = 0 :=
  Subtype.ext (Prod.ext (hz r hr).1 (hz r hr).2)

/-- **Positive compact radial support** of the joint curve, from the accepted localization. -/
theorem tsupport_jointCurve_subset (hv : SliceCore v) :
    ∃ c d : ℝ, 0 < c ∧ c < d ∧ tsupport (jointCurve hv) ⊆ Icc c d := by
  obtain ⟨c, d, hc, hcd, hz, _, _⟩ := core_radial_localization hv
  refine ⟨c, d, hc, hcd, closure_minimal (fun r hr => ?_) isClosed_Icc⟩
  by_contra hn
  exact hr (jointCurve_eq_zero_of_nmem hv hz hn)

theorem jointCurve_hasCompactSupport (hv : SliceCore v) : HasCompactSupport (jointCurve hv) := by
  obtain ⟨c, d, _, _, h⟩ := tsupport_jointCurve_subset hv
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h

theorem tsupport_jointCurve_subset_Ioi (hv : SliceCore v) :
    tsupport (jointCurve hv) ⊆ Ioi (0 : ℝ) := by
  obtain ⟨c, d, hc, _, h⟩ := tsupport_jointCurve_subset hv
  exact fun r hr => lt_of_lt_of_le hc (h hr).1

/-- **`CoreField` for the joint curve in `G`** (unchanged accepted definition): smoothness from helper
A's closed-subspace lemma, support clauses from the accepted localization. -/
theorem jointCurve_coreField (hv : SliceCore v) : CoreField (jointCurve hv) :=
  ⟨jointCurve_contDiff hv, jointCurve_hasCompactSupport hv, tsupport_jointCurve_subset_Ioi hv⟩

/-! ## 2. The projections commute with differentiation -/

theorem hasDerivAt_J_jointCurve (hv : SliceCore v) (r : ℝ) :
    HasDerivAt (fun t => J (jointCurve hv t)) (J (deriv (jointCurve hv) r)) r :=
  J.hasFDerivAt.comp_hasDerivAt r ((jointCurve_contDiff hv).differentiable (by simp) r).hasDerivAt

theorem hasDerivAt_A_jointCurve (hv : SliceCore v) (r : ℝ) :
    HasDerivAt (fun t => A (jointCurve hv t)) (A (deriv (jointCurve hv) r)) r :=
  A.hasFDerivAt.comp_hasDerivAt r ((jointCurve_contDiff hv).differentiable (by simp) r).hasDerivAt

/-- **Value projection of the derivative** is the derivative of the accepted value curve. -/
theorem J_deriv_jointCurve (hv : SliceCore v) (r : ℝ) :
    J (deriv (jointCurve hv) r) = deriv (fun t => valueRep hv t) r := by
  have h := (hasDerivAt_J_jointCurve hv r).deriv
  have hfun : (fun t => J (jointCurve hv t)) = fun t => valueRep hv t :=
    funext (fun t => J_jointCurve hv t)
  rw [← h, hfun]

/-- **Angular projection of the derivative** is the derivative of the accepted angular curve. -/
theorem A_deriv_jointCurve (hv : SliceCore v) (r : ℝ) :
    A (deriv (jointCurve hv) r) = deriv (fun t => angularRep hv t) r := by
  have h := (hasDerivAt_A_jointCurve hv r).deriv
  have hfun : (fun t => A (jointCurve hv t)) = fun t => angularRep hv t :=
    funext (fun t => A_jointCurve hv t)
  rw [← h, hfun]

/-- The value projection of the derivative is the accepted `L²` radial representative. -/
theorem J_deriv_jointCurve_eq_radialRep (hv : SliceCore v) (r : ℝ) :
    J (deriv (jointCurve hv) r) = radialRep hv r :=
  (J_deriv_jointCurve hv r).trans (deriv_valueRep_eq_radialRep hv r)

/-! ## 3. `RadialDerivativeMatch` on the very same curve -/

/-- **The accepted radial-derivative identity, on the joint curve**: consumes `deriv_valueRep_ae`
through the commutation above; no new analytic argument. -/
theorem jointCurve_radialDerivativeMatch (hv : SliceCore v) :
    RadialDerivativeMatch J (jointCurve hv) v := by
  intro r _
  rw [J_deriv_jointCurve hv r]
  exact deriv_valueRep_ae hv r

/-! ## 4. `JointAdmissionSpec` on the actual completed graph -/

/-- **Joint admission**: for every core, the joint curve is a `CoreField` curve in `G` whose value
and angular projections are the accepted representatives at every positive radius (indeed every radius). -/
theorem jointAdmissionSpec_G : JointAdmissionSpec G J A :=
  fun _ hv => ⟨jointCurve hv, jointCurve_coreField hv,
    fun r _ => J_jointCurve hv r, fun r _ => A_jointCurve hv r⟩

/-! ## 5. The physical energy bridge on the joint curve -/

theorem radialRep_represents (hv : SliceCore v) (r : ℝ) :
    (fun u => radialRep hv r u) =ᵐ[σplus] radialOutput v r :=
  (radialOutput_memLp hv r).coeFn_toLp

/-- Faithful norm of the accepted `L²` radial representative. -/
theorem norm_radialRep_sq (hv : SliceCore v) (r : ℝ) :
    ‖radialRep hv r‖ ^ 2 = ∫ u, ‖radialOutput v r u‖ ^ 2 ∂σplus := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ((radialRep_represents hv r).mono (fun u hu => ?_))
  simp only [hu, real_inner_self_eq_norm_sq]

/-- The angular integral of the accepted `radialEnergy` at radius `r` is the `r²`-weighted squared
norm of the radial representative (`radialOutput_norm_sq`, accepted). -/
theorem integral_radialEnergy_eq (hv : SliceCore v) (r : ℝ) :
    ∫ u, radialEnergy v r u ∂σplus = r ^ 2 * ‖radialRep hv r‖ ^ 2 := by
  rw [norm_radialRep_sq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
  exact (radialOutput_norm_sq v r u).symm

/-- **Integrability of the radial term** on `(0,∞)`, from the accepted product integrability by Fubini. -/
theorem radial_term_integrable (hv : SliceCore v) :
    Integrable (fun r => r ^ 2 * ‖radialRep hv r‖ ^ 2) (volume.restrict (Ioi (0:ℝ))) := by
  have hint : Integrable (fun p : ℝ × sphere (0 : E3) 1 => radialEnergy v p.1 p.2)
      ((volume.restrict (Ioi (0:ℝ))).prod σplus) := radialEnergy_integrable hv
  refine hint.integral_prod_left.congr (Eventually.of_forall (fun r => ?_))
  exact integral_radialEnergy_eq hv r

/-- **Integrability of the angular term** on `(0,∞)`, likewise. -/
theorem angular_term_integrable (hv : SliceCore v) :
    Integrable (fun r => ‖angularRep hv r‖ ^ 2) (volume.restrict (Ioi (0:ℝ))) := by
  have hint : Integrable (fun p : ℝ × sphere (0 : E3) 1 =>
      tangentialEnergy v p.1 p.2 + hardyEnergy v p.1 p.2)
      ((volume.restrict (Ioi (0:ℝ))).prod σplus) :=
    (tangentialEnergy_integrable hv).add (hardyEnergy_integrable hv)
  refine hint.integral_prod_left.congr (Eventually.of_forall (fun r => ?_))
  exact (norm_angularRep_sq hv r).symm

/-- The accepted radial energy is the half-line integral of the weighted radial-representative norm. -/
theorem radialEnergy_coneProd_eq (hv : SliceCore v) :
    (∫ p, radialEnergy v p.1 p.2 ∂coneProd)
      = ∫ r in Ioi (0:ℝ), r ^ 2 * ‖radialRep hv r‖ ^ 2 := by
  have hint : Integrable (fun p : ℝ × sphere (0 : E3) 1 => radialEnergy v p.1 p.2)
      ((volume.restrict (Ioi (0:ℝ))).prod σplus) := radialEnergy_integrable hv
  rw [coneProd_eq, integral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
  exact integral_radialEnergy_eq hv r

/-- **The physical left-hand energy bridge on the joint curve.**  The accepted physical energy
(`spatialDensity` against `spatialMeasure`) equals the half-line integral of the `r²`-weighted value
projection of the curve's derivative plus the angular projection of the curve. -/
theorem jointCurve_energy_bridge (hv : SliceCore v) :
    (∫ z, spatialDensity v z ∂spatialMeasure) =
      ∫ r in Set.Ioi (0 : ℝ),
        (r ^ 2 * ‖J (deriv (jointCurve hv) r)‖ ^ 2 + ‖A (jointCurve hv r)‖ ^ 2) := by
  rw [physical_energy_carrier hv, radialEnergy_coneProd_eq hv,
    ← integral_add (radial_term_integrable hv) (angular_term_integrable hv)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
  rw [J_deriv_jointCurve_eq_radialRep hv r, A_jointCurve hv r]

/-- The same bridge in the 007 consumer's own terms `ConeDeriv J w + ConeGraph A w`. -/
theorem physical_energy_coneDeriv_coneGraph (hv : SliceCore v) :
    (∫ z, spatialDensity v z ∂spatialMeasure)
      = ConeDeriv J (jointCurve hv) + ConeGraph A (jointCurve hv) := by
  have h1 : Integrable (fun r => r ^ 2 * ‖J (deriv (jointCurve hv) r)‖ ^ 2)
      (volume.restrict (Ioi (0:ℝ))) :=
    (radial_term_integrable hv).congr (Eventually.of_forall (fun r => by
      simp only [J_deriv_jointCurve_eq_radialRep]))
  have h2 : Integrable (fun r => ‖A (jointCurve hv r)‖ ^ 2) (volume.restrict (Ioi (0:ℝ))) :=
    (angular_term_integrable hv).congr (Eventually.of_forall (fun r => by simp only [A_jointCurve]))
  rw [jointCurve_energy_bridge hv]
  unfold ConeDeriv ConeGraph
  exact integral_add h1 h2

/-! ## 6. The combined capstone, one witness -/

/-- **One curve, all conclusions.**  For every actual core there is a single `CoreField` curve in the
completed graph `G` whose projections are the accepted representatives on every real radius, whose
value-projected derivative is the physical radial profile a.e. on `Splus` at every positive radius, and
whose weighted derivative/angular energy is the accepted physical energy. -/
theorem joint_admission_capstone (hv : SliceCore v) :
    ∃ w : ℝ → G, CoreField w ∧
      (∀ r : ℝ, J (w r) = valueRep hv r) ∧
      (∀ r : ℝ, A (w r) = angularRep hv r) ∧
      RadialDerivativeMatch J w v ∧
      (∫ z, spatialDensity v z ∂spatialMeasure) =
        ∫ r in Set.Ioi (0 : ℝ), (r ^ 2 * ‖J (deriv w r)‖ ^ 2 + ‖A (w r)‖ ^ 2) :=
  ⟨jointCurve hv, jointCurve_coreField hv, J_jointCurve hv, A_jointCurve hv,
    jointCurve_radialDerivativeMatch hv, jointCurve_energy_bridge hv⟩

end KWAngularJointAdmission

#print axioms KWAngularJointAdmission.jointCurve_coreField
#print axioms KWAngularJointAdmission.J_deriv_jointCurve
#print axioms KWAngularJointAdmission.jointCurve_radialDerivativeMatch
#print axioms KWAngularJointAdmission.jointAdmissionSpec_G
#print axioms KWAngularJointAdmission.radial_term_integrable
#print axioms KWAngularJointAdmission.jointCurve_energy_bridge
#print axioms KWAngularJointAdmission.physical_energy_coneDeriv_coneGraph
#print axioms KWAngularJointAdmission.joint_admission_capstone
