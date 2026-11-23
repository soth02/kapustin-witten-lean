import ActualTerms
import PolarInverse
import CConeEnergy

/-! # First actual angular carrier and its core representative

The carrier is the corrected Hilbert-sum codomain of the Opus008-completion
review: `Lp (EuclideanSpace ℝ ((Slot × Fin 3) ⊕ Slot)) 2 σplus` with
`σplus = volume.toSphere.restrict Splus`.  The `Slot × Fin 3` block carries the
three projected angular derivatives of each of the 24 slice coefficients; the
`Slot` block carries the height Hardy quotient `w_s / ω₂`.  Both blocks use the
Euclidean (l²) norm of the finite family, so the squared carrier norm is the
**angular integral** of `tangentialEnergy + hardyEnergy` — the second and third
groups of the accepted `coneDensity` — not the pointwise sum.

Every `SliceCore v` yields, at every real radius, an actual element of the carrier
(`angularRep`), and the accepted physical energy splits as

    ∫ spatialDensity v  =  ∫ radialEnergy ∂coneProd  +  ∫_{r>0} ‖angularRep hv r‖²

This is a carrier and a representative; it constructs no graph domain `G`, no bounded
`A : G →L AngularL2`, no `Γ J B`, and discharges no original103 supplier.  The exact
missing admission statement is recorded as `AngularAdmissionSpec` and consumed only by
the plumbing theorem `coneGraph_of_admission`; it is nowhere assumed to hold.
-/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularCarrier

open MeasureTheory Measure Set Metric Finset Filter
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWPhysPolar KWPhysDeriv KWPhysConeEnergy KWConeFubini KWCSliceJets
open KWCorePolarSupport KWCReview008Completion KWCCoreSupport KWCConeEnergy
open KWRegularityImports KWTargetPerturbation
open scoped ContDiff ENNReal Topology InnerProductSpace RealInnerProductSpace

variable {v : SliceCorrection}

/-! ## The carrier -/

/-- The actual angular measure on the upper hemisphere: Haar `toSphere` restricted
to `Splus`, exactly the measure inside the accepted `coneProd`. -/
def σplus : Measure (sphere (0 : E3) 1) := (volume : Measure E3).toSphere.restrict Splus

instance σplus_isFinite : IsFiniteMeasure σplus := by
  unfold σplus; infer_instance

/-- `coneProd` is literally the product of Lebesgue on `(0,∞)` with `σplus`. -/
theorem coneProd_eq : coneProd = (volume.restrict (Ioi (0:ℝ))).prod σplus := rfl

/-- Pointwise angular value: projected angular derivatives, then Hardy quotients. -/
abbrev AngularValue := EuclideanSpace ℝ ((Slot × Fin 3) ⊕ Slot)

/-- **The candidate codomain**, with the corrected Hilbert-sum norm. -/
abbrev AngularL2 := Lp AngularValue 2 σplus

/-- The angular output of a slice correction at radius `r` and direction `u`. -/
def angularOutput (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) : AngularValue :=
  (WithLp.equiv 2 _).symm (Sum.elim
    (fun p : Slot × Fin 3 => angularDeriv (fun q => sliceCoefficient v q p.1) u r p.2)
    (fun s : Slot => sliceCoefficient v (polarR r u) s / (u : E3) 2))

@[simp] theorem angularOutput_inl (r : ℝ) (u : sphere (0 : E3) 1) (s : Slot) (j : Fin 3) :
    angularOutput v r u (Sum.inl (s, j)) = angularDeriv (fun q => sliceCoefficient v q s) u r j := rfl

@[simp] theorem angularOutput_inr (r : ℝ) (u : sphere (0 : E3) 1) (s : Slot) :
    angularOutput v r u (Sum.inr s) = sliceCoefficient v (polarR r u) s / (u : E3) 2 := rfl

/-- **Faithful norm.**  The squared Euclidean norm of the angular value is exactly the
tangential-plus-Hardy part of the accepted cone density. -/
theorem angularOutput_norm_sq (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    ‖angularOutput v r u‖ ^ 2 = tangentialEnergy v r u + hardyEnergy v r u := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [angularOutput_inl, angularOutput_inr, tangentialEnergy, hardyEnergy]

/-! ## Regularity of the pointwise output in the direction -/

theorem polarR_continuous_dir (r : ℝ) :
    Continuous (fun u : sphere (0 : E3) 1 => polarR r u) :=
  (PiLp.continuous_equiv 2 (fun _ : Fin 3 => ℝ)).comp (continuous_const.smul continuous_subtype_val)

theorem projTangent_continuous_dir (x : E3) :
    Continuous (fun u : sphere (0 : E3) 1 => projTangent u x) := by
  unfold projTangent
  refine continuous_const.sub ((continuous_finset_sum _ (fun i _ => ?_)).smul continuous_subtype_val)
  exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

theorem angularDeriv_continuous_dir {f : SpatialPoint → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (r : ℝ) (j : Fin 3) :
    Continuous (fun u : sphere (0 : E3) 1 => angularDeriv f u r j) := by
  unfold angularDeriv
  refine ((hf.continuous_fderiv (by simp)).comp (polarR_continuous_dir r)).clm_apply ?_
  exact (PiLp.continuous_equiv 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_const.smul (projTangent_continuous_dir _))

theorem tangentialEnergy_continuous_dir (hv : SliceCore v) (r : ℝ) :
    Continuous (fun u : sphere (0 : E3) 1 => tangentialEnergy v r u) := by
  unfold tangentialEnergy
  refine continuous_finset_sum _ (fun s _ => continuous_finset_sum _ (fun j _ => ?_))
  exact (angularDeriv_continuous_dir (sliceCoefficient_core v hv s).1 r j).pow 2

/-- Measurability in the direction alone is a section of the accepted joint
measurability on `ℝ × sphere`; no Borel instance on the sphere is needed. -/
theorem hardyQuot_measurable_dir (hv : SliceCore v) (r : ℝ) (s : Slot) :
    Measurable (fun u : sphere (0 : E3) 1 => sliceCoefficient v (polarR r u) s / (u : E3) 2) :=
  ((((sliceCoefficient_core v hv s).1.continuous.measurable.comp polarR_prod_measurable).div
    (sphere_coord_measurable 2)).comp measurable_prodMk_left : Measurable
      (fun u : sphere (0 : E3) 1 => sliceCoefficient v (polarR (r, u).1 (r, u).2) s / ((r, u).2 : E3) 2))

theorem angularOutput_measurable_dir (hv : SliceCore v) (r : ℝ) :
    Measurable (fun u : sphere (0 : E3) 1 => angularOutput v r u) := by
  refine (EuclideanSpace.measurableEquiv _).symm.measurable.comp ?_
  refine measurable_pi_lambda _ (fun i => ?_)
  rcases i with ⟨s, j⟩ | s
  · exact ((actual_angularDeriv_measurable hv s j).comp measurable_prodMk_left : Measurable
      (fun u : sphere (0 : E3) 1 =>
        angularDeriv (fun q => sliceCoefficient v q s) (r, u).2 (r, u).1 j))
  · exact hardyQuot_measurable_dir hv r s

/-! ## Boundedness on the upper hemisphere, from the accepted support separation -/

theorem tsupport_coefficient_subset (v : SliceCorrection) (s : Slot) :
    tsupport (fun z => sliceCoefficient v z s) ⊆ tsupport (sliceValue v) := by
  apply closure_mono
  intro z hz hzero
  have ha : v.1 z = 0 := (Prod.ext_iff.mp hzero).1
  have hb : v.2 z = 0 := (Prod.ext_iff.mp hzero).2
  apply hz
  simp only [sliceCoefficient]
  split <;> simp [ha, hb]

/-- On `Splus`, every Hardy quotient of a core is bounded by `M / δ`, with `M` a bound
on the coefficient and `δ` the accepted height-ratio floor. -/
theorem hardyQuot_bound (hv : SliceCore v) (s : Slot) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, ∀ u : sphere (0 : E3) 1, u ∈ Splus →
      |sliceCoefficient v (polarR r u) s / (u : E3) 2| ≤ C := by
  obtain ⟨c, d, δ, _, _, hδ, _, hb⟩ := core_support_separation v hv
  obtain ⟨M, hM⟩ := (sliceCoefficient_core v hv s).1.continuous.bounded_above_of_compact_support
    (sliceCoefficient_core v hv s).2.1
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  refine ⟨M / δ, div_nonneg hM0 hδ.le, fun r u hu => ?_⟩
  have hu2 : 0 < (u : E3) 2 := hu
  by_cases hmem : polarR r u ∈ tsupport (sliceValue v)
  · have hh : 0 < polarR r u 2 := hv.2.2 hmem
    have hr : 0 < r := by
      have : polarR r u 2 = r * (u : E3) 2 := rfl
      rw [this] at hh
      exact pos_of_mul_pos_left hh hu2.le
    obtain ⟨_, _, hδu⟩ := polar_support_bounds v hb hr u hmem
    rw [abs_div, abs_of_pos hu2]
    exact div_le_div₀ hM0 (by simpa [Real.norm_eq_abs] using hM (polarR r u)) hδ hδu
  · have hz : polarR r u ∉ tsupport (fun z => sliceCoefficient v z s) :=
      fun h => hmem (tsupport_coefficient_subset v s h)
    rw [image_eq_zero_of_nmem_tsupport hz, zero_div, abs_zero]
    exact div_nonneg hM0 hδ.le

theorem hardyEnergy_bound (hv : SliceCore v) :
    ∃ C : ℝ, ∀ r : ℝ, ∀ u : sphere (0 : E3) 1, u ∈ Splus → hardyEnergy v r u ≤ C := by
  choose C hC0 hC using hardyQuot_bound hv
  refine ⟨∑ s : Slot, C s ^ 2, fun r u hu => ?_⟩
  unfold hardyEnergy
  refine Finset.sum_le_sum (fun s _ => ?_)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC s r u hu) 2

theorem tangentialEnergy_bound (hv : SliceCore v) (r : ℝ) :
    ∃ C : ℝ, ∀ u : sphere (0 : E3) 1, tangentialEnergy v r u ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (tangentialEnergy_continuous_dir hv r).continuousOn
  exact ⟨C, fun u => le_trans (le_abs_self _) (hC u (mem_univ u))⟩

/-! ## The representative in the carrier -/

/-- **Admission of the pointwise output.**  At every real radius, the angular output of
a core is in `L²(σplus)`.  Measurability and the bound are derived, not assumed. -/
theorem angularOutput_memLp (hv : SliceCore v) (r : ℝ) :
    MemLp (angularOutput v r) 2 σplus := by
  obtain ⟨CT, hCT⟩ := tangentialEnergy_bound hv r
  obtain ⟨CH, hCH⟩ := hardyEnergy_bound hv
  refine MemLp.of_bound (angularOutput_measurable_dir hv r).aestronglyMeasurable
    (Real.sqrt (CT + CH)) ?_
  rw [σplus, ae_restrict_iff' measurableSet_Splus]
  refine Eventually.of_forall (fun u hu => ?_)
  have hsq : ‖angularOutput v r u‖ ^ 2 ≤ CT + CH := by
    rw [angularOutput_norm_sq]
    exact add_le_add (hCT u) (hCH r u hu)
  calc ‖angularOutput v r u‖ = Real.sqrt (‖angularOutput v r u‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (CT + CH) := Real.sqrt_le_sqrt hsq

/-- The actual carrier element of a core at radius `r`. -/
def angularRep (hv : SliceCore v) (r : ℝ) : AngularL2 :=
  (angularOutput_memLp hv r).toLp (angularOutput v r)

theorem angularRep_represents (hv : SliceCore v) (r : ℝ) :
    (fun u => angularRep hv r u) =ᵐ[σplus] angularOutput v r :=
  (angularOutput_memLp hv r).coeFn_toLp

/-- **Faithful carrier norm.**  The squared `L²` norm of the representative is the
angular integral of the tangential-plus-Hardy density — an integral, not a pointwise sum. -/
theorem norm_angularRep_sq (hv : SliceCore v) (r : ℝ) :
    ‖angularRep hv r‖ ^ 2 = ∫ u, (tangentialEnergy v r u + hardyEnergy v r u) ∂σplus := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ((angularRep_represents hv r).mono (fun u hu => ?_))
  simp only [hu, real_inner_self_eq_norm_sq, angularOutput_norm_sq]

/-! ## Literal connection to the accepted physical energy -/

/-- **The physical energy through the carrier.**  For every `SliceCore v`,

    ∫ spatialDensity v ∂spatialMeasure
      = ∫ radialEnergy ∂coneProd + ∫_{r>0} ‖angularRep hv r‖² dr

with the radial term the accepted `r²`-weighted radial derivative energy and the
second term the actual carrier norm of the representative, integrated in `r`. -/
theorem physical_energy_carrier (hv : SliceCore v) :
    ∫ z, spatialDensity v z ∂spatialMeasure
      = (∫ p, radialEnergy v p.1 p.2 ∂coneProd)
        + ∫ r in Ioi (0:ℝ), ‖angularRep hv r‖ ^ 2 := by
  rw [physical_energy_split hv, add_assoc,
    ← integral_add (tangentialEnergy_integrable hv) (hardyEnergy_integrable hv)]
  congr 1
  have hint : Integrable (fun p : ℝ × sphere (0 : E3) 1 =>
      tangentialEnergy v p.1 p.2 + hardyEnergy v p.1 p.2)
      ((volume.restrict (Ioi (0:ℝ))).prod σplus) :=
    (tangentialEnergy_integrable hv).add (hardyEnergy_integrable hv)
  rw [coneProd_eq, integral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
  rw [norm_angularRep_sq]

/-! ## The exact missing admission statement, and the consumer plumbing -/

/-- **Not proved here.**  The open admission target for the 007 cone-core consumer:
a normed graph domain `G` and a bounded `A : G →L[ℝ] AngularL2` such that every core
has a radial `CoreField` curve `w` whose image under `A` is the actual representative
at every positive radius.  Joint smoothness of the physical field is not smoothness in
a graph norm; that implication is exactly what this predicate asks for. -/
def AngularAdmissionSpec (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : G →L[ℝ] AngularL2) : Prop :=
  ∀ v : SliceCorrection, ∀ hv : SliceCore v,
    ∃ w : ℝ → G, CoreField w ∧ ∀ r : ℝ, 0 < r → A (w r) = angularRep hv r

/-- **Consumer plumbing.**  If a curve `w` is admitted with `A (w r) = angularRep hv r`
for `r > 0`, then the 007 graph term `ConeGraph A w` is exactly the carrier part of the
physical energy.  This consumes the admission equation only; it does not prove it. -/
theorem coneGraph_of_admission {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : G →L[ℝ] AngularL2) (hv : SliceCore v) (w : ℝ → G)
    (hw : ∀ r : ℝ, 0 < r → A (w r) = angularRep hv r) :
    ConeGraph A w = ∫ r in Ioi (0:ℝ), ‖angularRep hv r‖ ^ 2 := by
  unfold ConeGraph
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  rw [hw r hr]

/-- Under the admission equation, the physical energy is the radial term plus the
consumer's graph term. -/
theorem physical_energy_coneGraph {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : G →L[ℝ] AngularL2) (hv : SliceCore v) (w : ℝ → G)
    (hw : ∀ r : ℝ, 0 < r → A (w r) = angularRep hv r) :
    ∫ z, spatialDensity v z ∂spatialMeasure
      = (∫ p, radialEnergy v p.1 p.2 ∂coneProd) + ConeGraph A w := by
  rw [coneGraph_of_admission A hv w hw, physical_energy_carrier hv]

end KWAngularCarrier

#print axioms KWAngularCarrier.angularOutput_norm_sq
#print axioms KWAngularCarrier.angularOutput_memLp
#print axioms KWAngularCarrier.norm_angularRep_sq
#print axioms KWAngularCarrier.physical_energy_carrier
#print axioms KWAngularCarrier.coneGraph_of_admission
#print axioms KWAngularCarrier.physical_energy_coneGraph
