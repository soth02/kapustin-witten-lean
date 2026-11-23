import ZeroJoin353
set_option autoImplicit false
noncomputable section
open Set
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0321 KWHremLocal363
open KWOneSided419
open KWA3HolderSpace
namespace OrdinaryHordUextMembership766

/-! Job 766 (ORDINARY-UEXT-298-Lean): the accepted Written theorem 298 in Lean, for every `k`,
`lam`, `HeightPatch Ω`. The proof ports the k = 0 collar argument of Integral383 (job 383, not in
the 353 import closure): on the open chart cube the realized extension equals `correctionValue w`;
above height 1 `HeightPatch` and the support clause force `correctionValue w = 0` nearby; on
`0 < y ≤ 1`, `rS y = y` and the sup-norm scaled jet is at most `scaledFirstJetSquare`. -/

section Aux
open MeasureTheory

/-- The realized target field `T268 k (ext268 k (cutR halfSpace 1 (correctionValue w)))`. -/
noncomputable def FF (k : ℕ) (w : Correction) : Point → KWA1BackgroundInteraction.State :=
  KWMW268.T268 k (KWMW268.ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)))

theorem Q0box_open (k : ℕ) : IsOpen (KWMW268.Q0box k) := by
  have h1 : IsOpen {p : Point | ∀ j : Fin 3, -KWMW268.a k < p (Fin.castSucc j) ∧
      p (Fin.castSucc j) < KWMW268.a k} := by
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j =>
      (isOpen_lt continuous_const (continuous_apply _)).inter (isOpen_lt (continuous_apply _) continuous_const)
  exact h1.inter KWMW272.Slab_open

/-- Tangential chart identity on the cube, every `k` (canonical `Ico (-a k) (a k)` representative). -/
theorem rho_tan_id (k : ℕ) {p : Point} (hp : p ∈ KWMW268.Q0box k) (j : Fin 3) :
    KWExtXlamS314.rho k p (Fin.castSucc j) = p (Fin.castSucc j) := by
  have h := hp.1 j
  rw [KWExtXlamS314.rho_tan, KWExtXlamS314.e_eq k _ 0
    ⟨by simp only [Int.cast_zero, zero_mul, sub_zero]; linarith [h.1],
     by simp only [Int.cast_zero, zero_mul, sub_zero]; linarith [h.2]⟩]
  simp

theorem rho_id (k : ℕ) {p : Point} (hp : p ∈ KWMW268.Q0box k) : KWExtXlamS314.rho k p = p := by
  funext i
  fin_cases i
  · exact rho_tan_id k hp 0
  · exact rho_tan_id k hp 1
  · exact rho_tan_id k hp 2
  · exact KWExtXlamS314.rho_three k p

/-- (2.1) of 298: the realized extension equals the raw field on the cube, every `k`. -/
theorem FF_eq (k : ℕ) (w : Correction) {p : Point} (hp : p ∈ KWMW268.Q0box k) :
    FF k w p = correctionValue w p := by
  have hT : ∀ v : KWMW268.MState k, KWMW268.T268 k v p = KWMW272.lift k v p := fun v => by
    simp only [KWMW268.T268, KWMW268.TV, KWMW272.lift, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp,
      dif_pos (KWMW268.Q0box_y hp)]
  unfold FF
  rw [hT, KWExtXlamS314.lift_ext_eq k _ (show p ∈ KWMW272.Slab from ⟨hp.2.1, hp.2.2⟩), rho_id k hp]

theorem FF_nhds (k : ℕ) (w : Correction) {p : Point} (hp : p ∈ KWMW268.Q0box k) :
    FF k w =ᶠ[nhds p] correctionValue w := by
  filter_upwards [(Q0box_open k).mem_nhds hp] with q hq using FF_eq k w hq

theorem cv_diff {Ω : Set Point} {lam : ℝ} {w : Correction} (hw : OrdinaryDomainData Ω lam w) {p : Point}
    (hp : p ∈ halfSpace) : DifferentiableAt ℝ (correctionValue w) p :=
  (hw.1.differentiableOn (by simp)).differentiableAt (KWExtXlamS314.halfSpace_open.mem_nhds hp)

/-- First `Xlam` conjunct, every `k`. -/
theorem diff_conj (k : ℕ) (lam : ℝ) (Ω : Set Point) (w : Correction) (hw : OrdinaryDomainData Ω lam w) :
    DifferentiableOn ℝ (FF k w) (KWMW268.Q0box k) := fun p hp =>
  ((cv_diff hw (show p ∈ halfSpace from hp.2.1)).congr_of_eventuallyEq
    (FF_nhds k w hp)).differentiableWithinAt

/-- Support: under `HeightPatch Ω`, domain data vanish above height 1. -/
theorem support_above {Ω : Set Point} {lam : ℝ} {w : Correction} (hΩ : HeightPatch Ω)
    (hw : OrdinaryDomainData Ω lam w) {q : Point} (hq : 1 < q 3) : correctionValue w q = 0 :=
  hw.2.1 q (show (0:ℝ) < q 3 by linarith) (fun h => by linarith [(hΩ q h).2])

/-- `coordDeriv` of a continuous-linear component equals the component of `fderiv` on `e_axis`. -/
theorem coordDeriv_comp {f : Point → KWA1BackgroundInteraction.State} {p : Point}
    (hf : DifferentiableAt ℝ f p) (L : KWA1BackgroundInteraction.State →L[ℝ] ℝ) (axis : Fin 4) :
    KWStaticKWDerivatives.coordDeriv (fun q => L (f q)) p axis = L (fderiv ℝ f p (Pi.single axis 1)) := by
  unfold KWStaticKWDerivatives.coordDeriv KWStaticKWDerivatives.slice
  have hL : HasFDerivAt (fun q => L (f q)) (L.comp (fderiv ℝ f p)) (Function.update p axis (p axis)) := by
    rw [Function.update_eq_self]; exact L.hasFDerivAt.comp p hf.hasFDerivAt
  exact (hL.comp_hasDerivAt (p axis) (hasDerivAt_update p axis (p axis))).deriv

/-- Component functionals `x ↦ x.1 i c`, `x ↦ x.2 i c`. -/
noncomputable def L1 (i : Fin 4) (c : Fin 3) : KWA1BackgroundInteraction.State →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj c).comp ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.fst ℝ KWStaticKWAlgebra.Fields KWStaticKWAlgebra.Fields))
noncomputable def L2 (i : Fin 4) (c : Fin 3) : KWA1BackgroundInteraction.State →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj c).comp ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ KWStaticKWAlgebra.Fields KWStaticKWAlgebra.Fields))

/-- (3.2): sup norm squared is at most the componentwise square sum. -/
theorem norm_sq_le (x : KWA1BackgroundInteraction.State) :
    ‖x‖ ^ 2 ≤ (∑ i, ∑ k, x.1 i k ^ 2) + ∑ i, ∑ k, x.2 i k ^ 2 := by
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = (∑ i, ∑ k, x.1 i k ^ 2) + ∑ i, ∑ k, x.2 i k ^ 2 := ⟨_, rfl⟩
  have h1 : 0 ≤ ∑ i, ∑ k, x.1 i k ^ 2 := by positivity
  have h2 : 0 ≤ ∑ i, ∑ k, x.2 i k ^ 2 := by positivity
  have hS : 0 ≤ S := by rw [hSd]; positivity
  have comp1 : ∀ i k, x.1 i k ^ 2 ≤ ∑ i, ∑ k, x.1 i k ^ 2 := fun i k =>
    (Finset.single_le_sum (f := fun k => x.1 i k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, x.1 i k ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))
  have comp2 : ∀ i k, x.2 i k ^ 2 ≤ ∑ i, ∑ k, x.2 i k ^ 2 := fun i k =>
    (Finset.single_le_sum (f := fun k => x.2 i k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, x.2 i k ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))
  have hn : ‖x‖ ≤ Real.sqrt S := by
    refine max_le ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_
      rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt (by linarith [comp1 i k, hSd])
    · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_
      rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt (by linarith [comp2 i k, hSd])
  calc ‖x‖ ^ 2 ≤ Real.sqrt S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = _ := by rw [Real.sq_sqrt hS, hSd]

/-- Pure algebra: sup-norm jet at most the componentwise jet. -/
theorem jet_alg (v : KWA1BackgroundInteraction.State) (d : Fin 4 → KWA1BackgroundInteraction.State) :
    ‖v‖ ^ 2 + ∑ ax, ‖d ax‖ ^ 2 ≤
      (∑ i, ∑ k, (v.1 i k ^ 2 + ∑ ax, (d ax).1 i k ^ 2)) + ∑ i, ∑ k, (v.2 i k ^ 2 + ∑ ax, (d ax).2 i k ^ 2) := by
  have hv := norm_sq_le v
  have hd : ∑ ax, ‖d ax‖ ^ 2 ≤ ∑ ax, ((∑ i, ∑ k, (d ax).1 i k ^ 2) + ∑ i, ∑ k, (d ax).2 i k ^ 2) :=
    Finset.sum_le_sum fun ax _ => norm_sq_le (d ax)
  have c1 : ∑ ax, ∑ i, ∑ k, (d ax).1 i k ^ 2 = ∑ i, ∑ k, ∑ ax, (d ax).1 i k ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have c2 : ∑ ax, ∑ i, ∑ k, (d ax).2 i k ^ 2 = ∑ i, ∑ k, ∑ ax, (d ax).2 i k ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  simp only [Finset.sum_add_distrib] at hd ⊢
  linarith

/-- (3.4): the jet comparison at a point of the half-space, any `Ω`. -/
theorem scaledJet_le {Ω : Set Point} {lam : ℝ} {w : Correction} (hw : OrdinaryDomainData Ω lam w) {p : Point}
    (hp : p ∈ halfSpace) :
    ‖correctionValue w p‖ ^ 2 + ∑ ax : Fin 4, ‖p 3 • fderiv ℝ (correctionValue w) p (Pi.single ax 1)‖ ^ 2 ≤
      KWA3WeightedDomainEntry.scaledFirstJetSquare w p := by
  have hd := cv_diff hw hp
  have e1 : ∀ i c ax, (p 3 • fderiv ℝ (correctionValue w) p (Pi.single ax 1)).1 i c =
      p 3 * KWStaticKWDerivatives.coordDeriv (fun q => w.1 q i c) p ax := fun i c ax => by
    rw [show (fun q => w.1 q i c) = fun q => L1 i c (correctionValue w q) from rfl, coordDeriv_comp hd]
    simp [L1]
  have e2 : ∀ i c ax, (p 3 • fderiv ℝ (correctionValue w) p (Pi.single ax 1)).2 i c =
      p 3 * KWStaticKWDerivatives.coordDeriv (fun q => w.2 q i c) p ax := fun i c ax => by
    rw [show (fun q => w.2 q i c) = fun q => L2 i c (correctionValue w q) from rfl, coordDeriv_comp hd]
    simp [L2]
  have h := jet_alg (correctionValue w p) (fun ax => p 3 • fderiv ℝ (correctionValue w) p (Pi.single ax 1))
  simp only [e1, e2] at h
  exact h

/-- (3.6): pointwise density bound on the chart cube, every `k`. -/
theorem density_le (k : ℕ) {Ω : Set Point} {lam : ℝ} {w : Correction} (hΩ : HeightPatch Ω)
    (hw : OrdinaryDomainData Ω lam w) {p : Point} (hp : p ∈ KWMW268.Q0box k) :
    ENNReal.ofReal (KWMW268.weightedDensity lam (FF k w) p) ≤
      (KWA3WeightedDomainEntry.heightWindow 1).indicator
        (fun q => ENNReal.ofReal (KWA3WeightedDomainEntry.ordinaryWeightedDensity lam w q)) p := by
  have hy0 : 0 < p 3 := hp.2.1
  have hJ : KWMW268.scaledJet (FF k w) p = ‖correctionValue w p‖ ^ 2 +
      ∑ ax : Fin 4, ‖KWMW268.rS (p 3) • fderiv ℝ (correctionValue w) p (Pi.single ax 1)‖ ^ 2 := by
    unfold KWMW268.scaledJet; rw [FF_eq k w hp, (FF_nhds k w hp).fderiv_eq]
  by_cases hy : p 3 ≤ 1
  · rw [Set.indicator_of_mem (show p ∈ KWA3WeightedDomainEntry.heightWindow 1 from ⟨hy0, hy⟩)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold KWMW268.weightedDensity KWA3WeightedDomainEntry.ordinaryWeightedDensity
    rw [hJ, KWMW268.rS_lo (by linarith : p 3 ≤ 2)]
    exact mul_le_mul_of_nonneg_left (scaledJet_le hw hy0) (Real.rpow_nonneg hy0.le _)
  · push_neg at hy
    have h0 : correctionValue w =ᶠ[nhds p] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hy] with q hq
      exact support_above hΩ hw hq
    have hz : KWMW268.weightedDensity lam (FF k w) p = 0 := by
      unfold KWMW268.weightedDensity; rw [hJ, h0.fderiv_eq, h0.eq_of_nhds]; simp
    rw [hz, ENNReal.ofReal_zero]; exact zero_le _

/-- (3.7): second `Xlam` conjunct, bounded by `ordinaryWeightedIntegral lam 1 w`, every `k`. -/
theorem lintegral_le (k : ℕ) {Ω : Set Point} {lam : ℝ} {w : Correction} (hΩ : HeightPatch Ω)
    (hw : OrdinaryDomainData Ω lam w) :
    ∫⁻ p in KWMW268.Q0box k, ENNReal.ofReal (KWMW268.weightedDensity lam (FF k w) p) ≤
      KWA3WeightedDomainEntry.ordinaryWeightedIntegral lam 1 w := by
  have hmeas : MeasurableSet (KWA3WeightedDomainEntry.heightWindow 1) :=
    KWExtXlamS314.halfSpace_open.measurableSet.inter
      (isClosed_le (continuous_apply 3) continuous_const).measurableSet
  calc ∫⁻ p in KWMW268.Q0box k, ENNReal.ofReal (KWMW268.weightedDensity lam (FF k w) p)
      ≤ ∫⁻ p in KWMW268.Q0box k, (KWA3WeightedDomainEntry.heightWindow 1).indicator
          (fun q => ENNReal.ofReal (KWA3WeightedDomainEntry.ordinaryWeightedDensity lam w q)) p :=
        setLIntegral_mono' (Q0box_open k).measurableSet fun p hp => density_le k hΩ hw hp
    _ ≤ ∫⁻ p, (KWA3WeightedDomainEntry.heightWindow 1).indicator
          (fun q => ENNReal.ofReal (KWA3WeightedDomainEntry.ordinaryWeightedDensity lam w q)) p :=
        setLIntegral_le_lintegral _ _
    _ = KWA3WeightedDomainEntry.ordinaryWeightedIntegral lam 1 w := lintegral_indicator hmeas _

theorem lintegral_conj (k : ℕ) {Ω : Set Point} {lam : ℝ} {w : Correction} (hΩ : HeightPatch Ω)
    (hw : OrdinaryDomainData Ω lam w) :
    ∫⁻ p in KWMW268.Q0box k, ENNReal.ofReal (KWMW268.weightedDensity lam (FF k w) p) < ⊤ :=
  lt_of_le_of_lt (lintegral_le k hΩ hw) hw.2.2.2

end Aux

theorem uext_ext268_mem_Xlam : ∀ (k : ℕ) (lam : ℝ) (Ω : Set Point) (w : Correction), HeightPatch Ω → OrdinaryDomainData Ω lam w →
    KWMW268.ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) ∈ KWMW268.Xlam k lam := by
  intro k lam Ω w hΩ hw
  exact ⟨diff_conj k lam Ω w hw, lintegral_conj k hΩ hw⟩

end OrdinaryHordUextMembership766
