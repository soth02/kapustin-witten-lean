import KerRealStep5RowA1SmoothRepresentative784

/-! Partial A1 regularization bridge (v789). No regularity premise, axiom or
A1 theorem is asserted; `hReg` appears only as an explicit hypothesis.
The target `smoothRepresentative_of_interiorRegularity` is not stated here. -/
set_option autoImplicit false
noncomputable section
namespace KerRealStep5RowA1SmoothRepRegularize789
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open KWE3JetCarrier121 KWSequential713 KWRegularityImports MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

/-- The admitted import, stated on `Fin m`, transported to any two finite
index types of equal cardinality (field space `ι`, output space `κ`). -/
theorem interiorRegularity_transport
    (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hcard : Fintype.card κ = Fintype.card ι)
    (A : Fin 3 → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (hA : ∀ ξ : SpatialPoint, ξ ≠ 0 → Function.Bijective
      (fun u : EuclideanSpace ℝ ι => ∑ j : Fin 3, ξ j • A j u))
    (V : SpatialPoint → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ))
    (hV : ContDiffOn ℝ (∞ : WithTop ℕ∞) V spatialH)
    (f : SpatialPoint → EuclideanSpace ℝ ι)
    (hf : ∀ K : Set SpatialPoint, IsCompact K → K ⊆ spatialH →
      MemLp f 2 (spatialMeasure.restrict K))
    (hw : ∀ φ : SpatialPoint → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ spatialH →
      (∀ j : Fin 3, Integrable (fun z => spatialCoordDeriv φ z j • A j (f z))
        spatialMeasure) ∧
      Integrable (fun z => φ z • V z (f z)) spatialMeasure ∧
      (∑ j : Fin 3, ∫ z, spatialCoordDeriv φ z j • A j (f z) ∂spatialMeasure) =
        (∫ z, φ z • V z (f z) ∂spatialMeasure)) :
    ∃ g : SpatialPoint → EuclideanSpace ℝ ι,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH ∧ f =ᵐ[spatialMeasure] g := by
  let ei : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin ι)
  let ek : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFinOfCardEq hcard)
  let Li : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    ei.toContinuousLinearEquiv
  let Li' : EuclideanSpace ℝ (Fin (Fintype.card ι)) →L[ℝ] EuclideanSpace ℝ ι :=
    ei.symm.toContinuousLinearEquiv
  let Lk : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    ek.toContinuousLinearEquiv
  have hLi' : ∀ x, Li' (Li x) = x := fun x => ei.symm_apply_apply x
  let A' : Fin 3 → EuclideanSpace ℝ (Fin (Fintype.card ι)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Fintype.card ι)) := fun j => Lk.comp ((A j).comp Li')
  let V' : SpatialPoint → (EuclideanSpace ℝ (Fin (Fintype.card ι)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Fintype.card ι))) := fun z => Lk.comp ((V z).comp Li')
  have hA' : ∀ ξ : SpatialPoint, ξ ≠ 0 → Function.Bijective
      (fun u => ∑ j : Fin 3, ξ j • A' j u) := by
    intro ξ hξ
    have heq : (fun u => ∑ j : Fin 3, ξ j • A' j u) =
        ek ∘ (fun u : EuclideanSpace ℝ ι => ∑ j : Fin 3, ξ j • A j u) ∘ ei.symm := by
      funext u
      simp [A', Lk, Li', map_sum, map_smul]
    rw [heq]
    exact ek.bijective.comp ((hA ξ hξ).comp ei.symm.bijective)
  have hV' : ContDiffOn ℝ (∞ : WithTop ℕ∞) V' spatialH :=
    contDiffOn_const.clm_comp (hV.clm_comp contDiffOn_const)
  have hf' : ∀ K : Set SpatialPoint, IsCompact K → K ⊆ spatialH →
      MemLp (fun z => Li (f z)) 2 (spatialMeasure.restrict K) :=
    fun K hK hKH => Li.comp_memLp' (hf K hK hKH)
  have hw' : ∀ φ : SpatialPoint → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ spatialH →
      (∀ j : Fin 3, Integrable (fun z => spatialCoordDeriv φ z j • A' j (Li (f z)))
        spatialMeasure) ∧
      Integrable (fun z => φ z • V' z (Li (f z))) spatialMeasure ∧
      (∑ j : Fin 3, ∫ z, spatialCoordDeriv φ z j • A' j (Li (f z)) ∂spatialMeasure) =
        (∫ z, φ z • V' z (Li (f z)) ∂spatialMeasure) := by
    intro φ hφ hc hs
    obtain ⟨h1, h2, h3⟩ := hw φ hφ hc hs
    have e1 : ∀ j : Fin 3, (fun z => spatialCoordDeriv φ z j • A' j (Li (f z))) =
        fun z => Lk (spatialCoordDeriv φ z j • A j (f z)) := by
      intro j
      funext z
      simp only [A', ContinuousLinearMap.comp_apply, hLi', map_smul]
    have e2 : (fun z => φ z • V' z (Li (f z))) = fun z => Lk (φ z • V z (f z)) := by
      funext z
      simp only [V', ContinuousLinearMap.comp_apply, hLi', map_smul]
    refine ⟨fun j => ?_, ?_, ?_⟩
    · rw [e1 j]
      exact Lk.integrable_comp (h1 j)
    · rw [e2]
      exact Lk.integrable_comp h2
    · simp only [e1, e2]
      rw [Lk.integral_comp_comm h2, ← h3, map_sum]
      exact Finset.sum_congr rfl (fun j _ => Lk.integral_comp_comm (h1 j))
  obtain ⟨g', hg', hfg'⟩ :=
    hReg (Fintype.card ι) A' hA' V' hV' (fun z => Li (f z)) hf' hw'
  refine ⟨fun z => Li' (g' z), Li'.contDiff.comp_contDiffOn hg', ?_⟩
  filter_upwards [hfg'] with z hz
  rw [← hz, hLi']

/-- The stored derivative group `j.succ` of a slice jet, as a field value. -/
noncomputable def derivProj (j : Fin 3) : SliceJetValue →L[ℝ] FieldValue :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (WithLp.equiv 2 (Slot → ℝ)).symm (fun c => w (j.succ, c))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem derivProj_apply (j : Fin 3) (w : SliceJetValue) (c : Slot) :
    derivProj j w c = w (j.succ, c) := rfl

/-- Coordinate derivative of a differentiable function, as a Fréchet derivative. -/
theorem coordDeriv_eq_fderiv (φ : SpatialPoint → ℝ) (hφ : Differentiable ℝ φ)
    (z : SpatialPoint) (j : Fin 3) :
    spatialCoordDeriv φ z j = fderiv ℝ φ z (Pi.single j 1) := by
  have hu : HasDerivAt (Function.update z j) (Pi.single j (1 : ℝ)) (z j) :=
    hasDerivAt_update z j (z j)
  have hφz : HasFDerivAt φ (fderiv ℝ φ z) (Function.update z j (z j)) := by
    rw [Function.update_eq_self]
    exact (hφ z).hasFDerivAt
  show deriv (fun s => φ (Function.update z j s)) (z j) = _
  exact (hφz.comp_hasDerivAt (z j) hu).deriv

/-- Test-function derivatives are continuous and vanish off `tsupport φ`. -/
theorem coordDeriv_test (φ : SpatialPoint → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (j : Fin 3) :
    Continuous (fun z => spatialCoordDeriv φ z j) ∧
      ∀ z, z ∉ tsupport φ → spatialCoordDeriv φ z j = 0 := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have he : (fun z => spatialCoordDeriv φ z j) = fun z => fderiv ℝ φ z (Pi.single j 1) := by
    funext z
    exact coordDeriv_eq_fderiv φ hd z j
  refine ⟨?_, fun z hz => ?_⟩
  · rw [he]
    exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  · rw [coordDeriv_eq_fderiv φ hd z j]
    have h0 : fderiv ℝ φ z = 0 := by
      by_contra hne
      exact hz (support_fderiv_subset ℝ hne)
    rw [h0]
    rfl

/-- A test function vanishes off its topological support. -/
theorem test_zero (φ : SpatialPoint → ℝ) (z : SpatialPoint) (hz : z ∉ tsupport φ) :
    φ z = 0 :=
  Function.nmem_support.mp (fun h => hz (subset_tsupport φ h))

/-- Vector form of accepted186's scalar weak gradients, against `spatialMeasure`,
with both integrands integrable (original negative weak-derivative sign). -/
theorem weak_vector (X : E3) (φ : SpatialPoint → ℝ)
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ spatialH) (j : Fin 3) :
    Integrable (fun z => spatialCoordDeriv φ z j • realize X z) spatialMeasure ∧
      Integrable (fun z => φ z • derivProj j ((X : SliceJetL2) z)) spatialMeasure ∧
      (∫ z, spatialCoordDeriv φ z j • realize X z ∂spatialMeasure) =
        -∫ z, φ z • derivProj j ((X : SliceJetL2) z) ∂spatialMeasure := by
  obtain ⟨hψc, hψ0⟩ := coordDeriv_test φ hφ j
  have hK : IsCompact (tsupport φ) := hc
  have hfin : spatialMeasure (tsupport φ) < ⊤ :=
    lt_of_le_of_lt (Measure.restrict_apply_le spatialH (tsupport φ)) hK.measure_lt_top
  haveI : IsFiniteMeasure (spatialMeasure.restrict (tsupport φ)) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  have hfK : IntegrableOn (realize X) (tsupport φ) spatialMeasure :=
    (realize_memLp_compact X hK).integrable one_le_two
  have hDK : IntegrableOn (fun z => derivProj j ((X : SliceJetL2) z)) (tsupport φ)
      spatialMeasure :=
    (((derivProj j).comp_memLp' (Lp.memLp (X : SliceJetL2))).restrict
      (tsupport φ)).integrable one_le_two
  have h1 : Integrable (fun z => spatialCoordDeriv φ z j • realize X z) spatialMeasure :=
    (hfK.continuousOn_smul hψc.continuousOn hK).integrable_of_forall_not_mem_eq_zero
      (fun z hz => by simp [hψ0 z hz])
  have h2 : Integrable (fun z => φ z • derivProj j ((X : SliceJetL2) z)) spatialMeasure :=
    (hDK.continuousOn_smul hφ.continuous.continuousOn hK).integrable_of_forall_not_mem_eq_zero
      (fun z hz => by simp [test_zero φ z hz])
  refine ⟨h1, h2, ?_⟩
  ext c
  have hp1 := (EuclideanSpace.proj c : FieldValue →L[ℝ] ℝ).integral_comp_comm h1
  have hp2 := (EuclideanSpace.proj c : FieldValue →L[ℝ] ℝ).integral_comp_comm h2
  have hneg : (-∫ z, φ z • derivProj j ((X : SliceJetL2) z) ∂spatialMeasure) c =
      -((∫ z, φ z • derivProj j ((X : SliceJetL2) z) ∂spatialMeasure) c) := rfl
  rw [hneg]
  change (EuclideanSpace.proj c : FieldValue →L[ℝ] ℝ) _ =
    -((EuclideanSpace.proj c : FieldValue →L[ℝ] ℝ) _)
  rw [← hp1, ← hp2]
  have hw := (KWE3WeakGrad186.E3_weakGrad X c).2.2 φ ⟨hφ, hc, hs⟩ j
  have hout : ∀ z, z ∉ spatialH → z ∉ tsupport φ := fun z hz hz' => hz (hs hz')
  have hL : (∫ z, (EuclideanSpace.proj c : FieldValue →L[ℝ] ℝ)
      (spatialCoordDeriv φ z j • realize X z) ∂spatialMeasure) =
      ∫ z, realize X z c * spatialCoordDeriv φ z j := by
    simp only [spatialMeasure]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1
      funext z
      simp [mul_comm]
    · intro z hz
      simp [hψ0 z (hout z hz)]
  have hR : (∫ z, (EuclideanSpace.proj c : FieldValue →L[ℝ] ℝ)
      (φ z • derivProj j ((X : SliceJetL2) z)) ∂spatialMeasure) =
      ∫ z, (X : SliceJetL2) z (j.succ, c) * φ z := by
    simp only [spatialMeasure]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1
      funext z
      simp [derivProj_apply, mul_comm]
    · intro z hz
      simp [test_zero φ z (hout z hz)]
  rw [hL, hR]
  exact hw

/-- A first-order system with constant principal maps, satisfied almost everywhere
by the stored jet of an original `X`, yields the import's integrable weak identity
(positive right-hand side, forced by integration by parts). -/
theorem weak_identity_of_system (X : E3)
    (A : Fin 3 → FieldValue →L[ℝ] KWA3OutputL2.OutputValue)
    (V : SpatialPoint → (FieldValue →L[ℝ] KWA3OutputL2.OutputValue))
    (hsys : ∀ᵐ z ∂spatialMeasure,
      ∑ j : Fin 3, A j (derivProj j ((X : SliceJetL2) z)) + V z (realize X z) = 0)
    (φ : SpatialPoint → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ spatialH) :
    (∀ j : Fin 3, Integrable (fun z => spatialCoordDeriv φ z j • A j (realize X z))
      spatialMeasure) ∧
    Integrable (fun z => φ z • V z (realize X z)) spatialMeasure ∧
    (∑ j : Fin 3, ∫ z, spatialCoordDeriv φ z j • A j (realize X z) ∂spatialMeasure) =
      (∫ z, φ z • V z (realize X z) ∂spatialMeasure) := by
  have W := fun j => weak_vector X φ hφ hc hs j
  have e1 : ∀ j : Fin 3, (fun z => spatialCoordDeriv φ z j • A j (realize X z)) =
      fun z => A j (spatialCoordDeriv φ z j • realize X z) := by
    intro j
    funext z
    rw [map_smul]
  have hsum : Integrable (fun z => -∑ j : Fin 3, A j (φ z • derivProj j ((X : SliceJetL2) z)))
      spatialMeasure :=
    (integrable_finset_sum _ (fun j _ => (A j).integrable_comp (W j).2.1)).neg
  have hae : (fun z => -∑ j : Fin 3, A j (φ z • derivProj j ((X : SliceJetL2) z))) =ᵐ[spatialMeasure]
      fun z => φ z • V z (realize X z) := by
    filter_upwards [hsys] with z hz
    have hv : V z (realize X z) = -∑ j : Fin 3, A j (derivProj j ((X : SliceJetL2) z)) :=
      eq_neg_of_add_eq_zero_right hz
    rw [hv, smul_neg, Finset.smul_sum]
    simp only [map_smul]
  refine ⟨fun j => ?_, hsum.congr hae, ?_⟩
  · rw [e1 j]
    exact (A j).integrable_comp (W j).1
  · rw [← integral_congr_ae hae, integral_neg,
      integral_finset_sum _ (fun j _ => (A j).integrable_comp (W j).2.1)]
    simp only [e1]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [(A j).integral_comp_comm (W j).1, (A j).integral_comp_comm (W j).2.1, (W j).2.2,
      map_neg]

/-- The hReg application at an original `X`: a constant-principal elliptic system
with smooth potential, satisfied a.e. by the stored jet of `X`, yields an
interior-smooth value representative of `realize X`. -/
theorem smooth_value_of_system
    (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity) (X : E3)
    (A : Fin 3 → FieldValue →L[ℝ] KWA3OutputL2.OutputValue)
    (hA : ∀ ξ : SpatialPoint, ξ ≠ 0 → Function.Bijective
      (fun u : FieldValue => ∑ j : Fin 3, ξ j • A j u))
    (V : SpatialPoint → (FieldValue →L[ℝ] KWA3OutputL2.OutputValue))
    (hV : ContDiffOn ℝ (∞ : WithTop ℕ∞) V spatialH)
    (hsys : ∀ᵐ z ∂spatialMeasure,
      ∑ j : Fin 3, A j (derivProj j ((X : SliceJetL2) z)) + V z (realize X z) = 0) :
    ∃ g : SpatialPoint → FieldValue,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH ∧ g =ᵐ[spatialMeasure] realize X := by
  obtain ⟨g, hg, hfg⟩ := interiorRegularity_transport hReg (ι := Slot)
    (κ := Fin 8 × Fin 3) (by rfl) A hA V hV (realize X)
    (fun K hK _ => realize_memLp_compact X hK)
    (fun φ hφ hc hs => weak_identity_of_system X A V hsys φ hφ hc hs)
  exact ⟨g, hg, hfg.symm⟩

end KerRealStep5RowA1SmoothRepRegularize789
