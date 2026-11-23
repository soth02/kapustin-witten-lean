import A3CompletedEquation
import A3WeakTesting
import A2NonlinearRealization
import A3LocalWeakLimit
import A3PhysicalSmoothLocal
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
namespace KWA3WeakResidualLimit
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWRegularityImports KWCoreEnergyFinite KWA2CoreSobolev KWA3CoreLinear
open KWA3EnergyCarrier KWA3OutputL2 KWA3StaticCore KWA3StaticClosable
open KWA3CompletedDifference KWA3CompletedFibers KWA3CompletedEquation
open KWA3L2Multiplier KWA3WeakTesting KWA2ResidualDecomposition
open KWA1IntegralWeight KWA1JetCoefficients
open KWA3LinearRealization KWA3StaticGraph KWWeightedAugmentedSource
open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem core_sequence_of_represents (nu : ℝ) (X : EnergyCarrier nu)
    (u : ℕ → Correction) (j : ℕ → JetL2)
    (hu : ∀ n, core (u n) ∧ Represents nu (u n) (j n))
    (hj : Tendsto j atTop (𝓝 X.val)) :
    Tendsto (fun n => coreElement nu (u n) (hu n).1) atTop (𝓝 X) := by
  apply tendsto_subtype_rng.mpr
  have he (n : ℕ) : j n = (coreElement nu (u n) (hu n).1).val :=
    representative_unique nu (u n) (hu n).1 (j n) (hu n).2
  simpa only [← he] using hj

theorem staticFiber_continuousOn (d : Data) (hs : ScalarSmooth d) (nu : ℝ) :
    ContinuousOn (staticFiber d nu) halfSpace := by
  have hq : ContinuousOn (fun p : Point => nu / (1 + p 3)) halfSpace := by
    apply ContinuousOn.div continuousOn_const
      (continuousOn_const.add (continuous_apply 3).continuousOn)
    intro p hp
    have hy : 0 < p 3 := hp
    positivity
  have hshear : ContinuousOn (fun p : Point => jetShear (nu/(1+p 3))) halfSpace :=
    continuousOn_const.add (hq.smul continuousOn_const)
  exact continuousOn_const.clm_comp ((static_coefficients_continuous d hs).clm_comp hshear)

/-- Only the static coefficient on a fixed interior compact set is bounded.
There is no asserted global static extension or graph-domain equality. -/
theorem compact_static_multiplier (d : Data) (hs : ScalarSmooth d) (nu : ℝ)
    (K : Set Point) (hK : IsCompact K) (hKH : K ⊆ halfSpace) :
    ∃ T : JetL2 →L[ℝ] OutputL2, ∀ X : JetL2,
      ∀ᵐ p ∂halfSpaceMeasure, p ∈ K → T X p = staticFiber d nu p (X p) := by
  classical
  let A : Point → JetValue →L[ℝ] OutputValue := K.indicator (staticFiber d nu)
  have hH : MeasurableSet (halfSpace : Set Point) :=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  have hA : AEStronglyMeasurable A halfSpaceMeasure :=
    ((staticFiber_continuousOn d hs nu).aestronglyMeasurable hH).indicator hK.measurableSet
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    ((staticFiber_continuousOn d hs nu).mono hKH)
  have hb : ∀ᵐ p ∂halfSpaceMeasure, ‖A p‖ ≤ max C 0 := by
    apply Eventually.of_forall
    intro p
    by_cases hp : p ∈ K
    · simpa [A,Set.indicator_of_mem hp] using (hC p hp).trans (le_max_left C 0)
    · simp [A,Set.indicator_of_not_mem hp,le_max_right C 0]
  let T := multiplier A hA (max C 0) (le_max_right C 0) hb
  refine ⟨T,?_⟩
  intro X
  filter_upwards [multiplier_represents A hA (max C 0) (le_max_right C 0) hb X] with p hp
  intro hpK
  simpa only [A,Set.indicator_of_mem hpK] using hp

/-- A compact test only sees the supplied local representative. -/
theorem pairing_eq_of_local_rep (f : Point → ℝ) (hf : scalarTest f)
    (r : Fin 8) (k : Fin 3) (Y : OutputL2) (E : Point → OutputValue)
    (he : ∀ᵐ p ∂halfSpaceMeasure, p ∈ tsupport f → Y p = E p) :
    testPairing f hf r k Y = ∫ p, f p * E p (r,k) ∂halfSpaceMeasure := by
  have hr : RepresentsOutput (fun p => unpack (Y p)) Y :=
    Eventually.of_forall (fun p => by ext a; rfl)
  rw [testPairing_eq_integral f hf r k _ Y hr]
  apply integral_congr_ae
  filter_upwards [he] with p hp
  by_cases hpf : p ∈ tsupport f
  · simp only [unpack,hp hpf]
  · simp [image_eq_zero_of_nmem_tsupport hpf]

theorem test_integrable_of_local_rep (f : Point → ℝ) (hf : scalarTest f)
    (r : Fin 8) (k : Fin 3) (Y : OutputL2) (E : Point → OutputValue)
    (he : ∀ᵐ p ∂halfSpaceMeasure, p ∈ tsupport f → Y p = E p) :
    Integrable (fun p => f p * E p (r,k)) halfSpaceMeasure := by
  have hr : RepresentsOutput (fun p => unpack (Y p)) Y :=
    Eventually.of_forall (fun p => by ext a; rfl)
  apply (test_integrable f hf r k _ Y hr).congr
  filter_upwards [he] with p hp
  by_cases hpf : p ∈ tsupport f
  · simp only [unpack,hp hpf]
  · simp [image_eq_zero_of_nmem_tsupport hpf]

/-- Exact completed fibers on an arbitrary carrier element, localized only
in the unbounded static coefficient. All other maps have literal core meanings. -/
theorem localized_expression_represents (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ)
    (D : EnergyCarrier nu →L[ℝ] OutputL2)
    (hD : KWA3CarrierDifference.CoreRestriction d s nu D)
    (Q : EnergyCarrier nu →L[ℝ] EnergyCarrier nu →L[ℝ] OutputL2)
    (hQ : KWA2CompletedQuadratic.CoreRestriction d s nu Q)
    (F : OutputL2) (hF : RepresentsOutput (residual d nu s 0) F)
    (K : Set Point) (S : JetL2 →L[ℝ] OutputL2)
    (hS : ∀ J : JetL2, ∀ᵐ p ∂halfSpaceMeasure,
      p ∈ K → S J p = staticFiber d nu p (J p))
    (X : EnergyCarrier nu) :
    ∀ᵐ p ∂halfSpaceMeasure, p ∈ K →
      (S X.val + D X + Q X X + F) p = completedExpression d s nu X p := by
  filter_upwards [hS X.val, difference_represents d s hg nu D hD X,
    quadratic_represents d s hg nu Q hQ X,hF,
    Lp.coeFn_add (S X.val) (D X),Lp.coeFn_add (S X.val+D X) (Q X X),
    Lp.coeFn_add (S X.val+D X+Q X X) F] with p hs hd hq hf ha hb hc
  intro hp
  simp only [Pi.add_apply] at ha hb hc
  rw [hc,hb,ha,hs hp,hd,hq,hf]
  rfl

theorem core_residual_output_represents (d : Data) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (nu : ℝ)
    (hB : SmoothCorrection (approximation d s))
    (D : EnergyCarrier nu →L[ℝ] OutputL2)
    (hD : KWA3CarrierDifference.CoreRestriction d s nu D)
    (Q : EnergyCarrier nu →L[ℝ] EnergyCarrier nu →L[ℝ] OutputL2)
    (hQ : KWA2CompletedQuadratic.CoreRestriction d s nu Q)
    (F : OutputL2) (hF : RepresentsOutput (residual d nu s 0) F)
    (u : Correction) (hu : Core u) :
    RepresentsOutput (residual d nu s u)
      (staticCoreOutput d hs nu u hu + D (coreElement nu u hu) +
        Q (coreElement nu u hu) (coreElement nu u hu) + F) := by
  let X := coreElement nu u hu
  have hL := alignedCoreOutput_represents d hs s nu D hD u hu
  filter_upwards [hL,hQ u hu,hF,
    Lp.coeFn_add (staticCoreOutput d hs nu u hu+D X) (Q X X),
    Lp.coeFn_add (staticCoreOutput d hs nu u hu+D X+Q X X) F,
    ae_restrict_mem (isOpen_lt continuous_const (continuous_apply 3)).measurableSet]
    with p hl hq hf ha hb hp
  have hpF : alignment d s p ∈ halfSpace := by
    change 0 < alignment d s p 3
    rw [alignment_height]
    exact hp
  have hBd : DifferentiableAt ℝ (correctionValue (approximation d s))
      (alignment d s p) :=
    ((hB.differentiableOn (by simp)) _ hpF).differentiableAt
      ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hpF)
  have he := aligned_decomposition d nu s hg u hu p hBd
  change (staticCoreOutput d hs nu u hu+D X+Q X X+F) p=pack (residual d nu s u p)
  simp only [Pi.add_apply] at ha hb
  change (staticCoreOutput d hs nu u hu+D X) p = _ at hl
  change (Q X X) p = _ at hq
  rw [hb,ha,hl,hq,hf,he]
  simp only [←packMap_apply,map_add]
  abel

theorem localized_core_residual_represents (d : Data) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (nu : ℝ)
    (hB : SmoothCorrection (approximation d s))
    (D : EnergyCarrier nu →L[ℝ] OutputL2)
    (hD : KWA3CarrierDifference.CoreRestriction d s nu D)
    (Q : EnergyCarrier nu →L[ℝ] EnergyCarrier nu →L[ℝ] OutputL2)
    (hQ : KWA2CompletedQuadratic.CoreRestriction d s nu Q)
    (F : OutputL2) (hF : RepresentsOutput (residual d nu s 0) F)
    (K : Set Point) (S : JetL2 →L[ℝ] OutputL2)
    (hS : ∀ J : JetL2, ∀ᵐ p ∂halfSpaceMeasure,
      p ∈ K → S J p = staticFiber d nu p (J p))
    (u : Correction) (hu : Core u) :
    ∀ᵐ p ∂halfSpaceMeasure, p ∈ K →
      (S (coreElement nu u hu).val + D (coreElement nu u hu) +
        Q (coreElement nu u hu) (coreElement nu u hu) + F) p = pack (residual d nu s u p) := by
  let X := coreElement nu u hu
  let C := staticCoreOutput d hs nu u hu
  have hC := graph_fiber_identity d hs nu X C (core_pair_mem d hs nu u hu)
  filter_upwards [hS X.val,hC,
    core_residual_output_represents d hs s hg nu hB D hD Q hQ F hF u hu,
    Lp.coeFn_add (S X.val) (D X),Lp.coeFn_add (S X.val+D X) (Q X X),
    Lp.coeFn_add (S X.val+D X+Q X X) F,
    Lp.coeFn_add C (D X),Lp.coeFn_add (C+D X) (Q X X),
    Lp.coeFn_add (C+D X+Q X X) F] with p hs hc hr ha hb he hca hcb hce
  intro hp
  simp only [Pi.add_apply] at ha hb he hca hcb hce
  rw [he,hb,ha,hs hp,←hc,←hca,←hcb,←hce]
  exact hr

/-- Every actual strongly convergent core sequence has the same compact-test
residual limit. No inverse and no minimal closed-graph membership is used. -/
theorem core_residual_test_limit (d : Data) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (nu : ℝ)
    (hB : SmoothCorrection (approximation d s))
    (D : EnergyCarrier nu →L[ℝ] OutputL2)
    (hD : KWA3CarrierDifference.CoreRestriction d s nu D)
    (Q : EnergyCarrier nu →L[ℝ] EnergyCarrier nu →L[ℝ] OutputL2)
    (hQ : KWA2CompletedQuadratic.CoreRestriction d s nu Q)
    (F : OutputL2) (hF : RepresentsOutput (residual d nu s 0) F)
    (X : EnergyCarrier nu) (u : ℕ → Correction) (hu : ∀ n, Core (u n))
    (ht : Tendsto (fun n => coreElement nu (u n) (hu n)) atTop (𝓝 X))
    (f : Point → ℝ) (hf : scalarTest f) (r : Fin 8) (k : Fin 3) :
    Integrable (fun p => f p * completedExpression d s nu X p (r,k)) halfSpaceMeasure ∧
    Tendsto (fun n => ∫ p, f p * residual d nu s (u n) p r k ∂halfSpaceMeasure)
      atTop (𝓝 (∫ p, f p * completedExpression d s nu X p (r,k) ∂halfSpaceMeasure)) := by
  obtain ⟨S,hS⟩ := compact_static_multiplier d hs nu (tsupport f) hf.2.1 hf.2.2
  let V := fun n => coreElement nu (u n) (hu n)
  let R := fun n => S (V n).val + D (V n) + Q (V n) (V n) + F
  let R0 := S X.val + D X + Q X X + F
  have hs0 := S.continuous.continuousAt.tendsto.comp
    ((carrierInclusion nu).continuous.continuousAt.tendsto.comp ht)
  have hd0 := D.continuous.continuousAt.tendsto.comp ht
  have hq0 := KWA2QuadraticContinuity.diagonal_tendsto Q V X ht
  have hr : Tendsto R atTop (𝓝 R0) := ((hs0.add hd0).add hq0).add tendsto_const_nhds
  have hrep := localized_expression_represents d s hg nu D hD Q hQ F hF
    (tsupport f) S hS X
  refine ⟨test_integrable_of_local_rep f hf r k R0 _ hrep,?_⟩
  have he (n : ℕ) : testPairing f hf r k (R n) =
      ∫ p, f p * residual d nu s (u n) p r k ∂halfSpaceMeasure := by
    exact pairing_eq_of_local_rep f hf r k (R n) (fun p => pack (residual d nu s (u n) p))
      (localized_core_residual_represents d hs s hg nu hB D hD Q hQ F hF
        (tsupport f) S hS (u n) (hu n))
  have he0 := pairing_eq_of_local_rep f hf r k R0 _ hrep
  have hp := (testPairing f hf r k).continuous.continuousAt.tendsto.comp hr
  simpa only [Function.comp_def,he,he0] using hp

/-- The original universally quantified test-limit solution has the actual
completed compact-test equations, not just the contraction branch. -/
theorem weak_solution_completed_tests (d : Data) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (nu : ℝ)
    (hB : SmoothCorrection (approximation d s))
    (D : EnergyCarrier nu →L[ℝ] OutputL2)
    (hD : KWA3CarrierDifference.CoreRestriction d s nu D)
    (Q : EnergyCarrier nu →L[ℝ] EnergyCarrier nu →L[ℝ] OutputL2)
    (hQ : KWA2CompletedQuadratic.CoreRestriction d s nu Q)
    (F : OutputL2) (hF : RepresentsOutput (residual d nu s 0) F)
    (X : EnergyCarrier nu) (hX : WeakSolution d nu s X)
    (f : Point → ℝ) (hf : scalarTest f) (r : Fin 8) (k : Fin 3) :
    Integrable (fun p => f p * completedExpression d s nu X p (r,k)) halfSpaceMeasure ∧
      (∫ p, f p * completedExpression d s nu X p (r,k) ∂halfSpaceMeasure) = 0 := by
  obtain ⟨u,j,hu,hj,he⟩ := hX
  have ht := core_sequence_of_represents nu X u j hu hj
  obtain ⟨hi,hl⟩ := core_residual_test_limit d hs s hg nu hB D hD Q hQ F hF X
    u (fun n => (hu n).1) ht f hf r k
  exact ⟨hi,tendsto_nhds_unique hl (he f hf r k).2⟩

/-- Local L2 membership of the full expression uses only compact static
coefficient bounds; perturbation, quadratic and forcing are actual L2 maps. -/
theorem completed_expression_compact_memLp (d : Data) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (nu : ℝ)
    (D : EnergyCarrier nu →L[ℝ] OutputL2)
    (hD : KWA3CarrierDifference.CoreRestriction d s nu D)
    (Q : EnergyCarrier nu →L[ℝ] EnergyCarrier nu →L[ℝ] OutputL2)
    (hQ : KWA2CompletedQuadratic.CoreRestriction d s nu Q)
    (F : OutputL2) (hF : RepresentsOutput (residual d nu s 0) F)
    (X : EnergyCarrier nu) (K : Set Point) (hK : IsCompact K) (hKH : K ⊆ halfSpace)
    (r : Fin 8) (k : Fin 3) :
    MemLp (fun p => completedExpression d s nu X p (r,k)) 2
      (halfSpaceMeasure.restrict K) := by
  obtain ⟨S,hS⟩ := compact_static_multiplier d hs nu K hK hKH
  let R := S X.val + D X + Q X X + F
  have hr := localized_expression_represents d s hg nu D hD Q hQ F hF K S hS X
  have hm : MemLp (fun p => R p (r,k)) 2 halfSpaceMeasure :=
    (PiLp.proj (p := (2 : ENNReal)) (𝕜 := ℝ)
      (fun _ : Fin 8 × Fin 3 => ℝ) (r,k)).comp_memLp' (Lp.memLp R)
  apply (hm.mono_measure Measure.restrict_le_self).ae_eq
  filter_upwards [ae_restrict_of_ae hr,ae_restrict_mem hK.measurableSet] with p hp hpK
  exact congrArg (fun z : OutputValue => z (r,k)) (hp hpK)

theorem completed_expression_locally_integrable (d : Data) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (nu : ℝ)
    (D : EnergyCarrier nu →L[ℝ] OutputL2)
    (hD : KWA3CarrierDifference.CoreRestriction d s nu D)
    (Q : EnergyCarrier nu →L[ℝ] EnergyCarrier nu →L[ℝ] OutputL2)
    (hQ : KWA2CompletedQuadratic.CoreRestriction d s nu Q)
    (F : OutputL2) (hF : RepresentsOutput (residual d nu s 0) F)
    (X : EnergyCarrier nu) (r : Fin 8) (k : Fin 3) :
    LocallyIntegrableOn (fun p => completedExpression d s nu X p (r,k))
      halfSpace halfSpaceMeasure := by
  rw [locallyIntegrableOn_iff KWA3SmoothCoreTools.halfSpace_open.isLocallyClosed]
  intro K hKH hK
  letI := KWA3PhysicalSmoothLocal.compact_finite K hK
  exact (completed_expression_compact_memLp d hs s hg nu D hD Q hQ F hF
    X K hK hKH r k).integrable (by norm_num)

end KWA3WeakResidualLimit
