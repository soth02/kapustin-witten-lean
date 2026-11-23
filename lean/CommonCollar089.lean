/-
Packet 089, LANE B: the fixed-`(p, r)` support collar and the inverse-height
transport.

Delivers, against the frozen `EnergyData089`:
* `common_collar089` — ONE height `δ > 0`, depending on `p` and `r` but NOT on the
  Fejer order `N`, below which the sampled value of the ORIGINAL field and of
  EVERY Fejer field vanishes;
* `rest_unif089` — uniform convergence of the whole value-driven part `Rst089`
  (inverse-height singular block PLUS the accepted bounded 042 remainder), from
  uniform convergence of the sampled values alone;
* `rest_bound089` — a uniform sup bound for the original `Rst089`.

Nothing here divides by zero: the inverse height is only ever used where the
collar bound `δ ≤ (w : E3) 2` holds, and on the collar both fields vanish.
-/
import EnergyData089

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWCollarB089

open MeasureTheory Measure Metric Set
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWInteger084 KWEnergy085
open KWValueCarrier KWAngularOperator KWSingular035 KWSingular035B KWEnergyData089
open scoped RealInnerProductSpace ENNReal

/-! ## 0. Two elementary facts about the unit sphere -/

theorem abs_coord_le_one (w : sphere (0 : E3) 1) (i : Fin 3) : |(w : E3) i| ≤ 1 := by
  have hsum : ∑ j : Fin 3, ((w : E3) j) ^ 2 = 1 := KWPhysDeriv.sphere_sq_sum w
  have hsingle : ((w : E3) i) ^ 2 ≤ ∑ j : Fin 3, ((w : E3) j) ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin 3 => ((w : E3) j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hle : ((w : E3) i) ^ 2 ≤ 1 := by linarith
  nlinarith [abs_nonneg ((w : E3) i), sq_abs ((w : E3) i)]

theorem norm_coe_sphere (w : sphere (0 : E3) 1) : ‖(w : E3)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp w.2

/-! ## 1. The bounded fiber blocks -/

/-- `x ↦ M n x` as a continuous linear map, from the ACCEPTED fiber linearity. -/
def MLin (n : E3) : ValueVec →L[ℝ] ValueVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => M n x
      map_add' := KWSingular037.M_add n
      map_smul' := fun c x => by simpa using KWSingular037.M_smul n c x }

def M0Lin : ValueVec →L[ℝ] ValueVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => M0 x
      map_add' := KWSingular037.M0_add
      map_smul' := fun c x => by simpa using KWSingular037.M0_smul c x }

def M1Lin : ValueVec →L[ℝ] ValueVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => M1 x
      map_add' := KWSingular037.M1_add
      map_smul' := fun c x => by simpa using KWSingular037.M1_smul c x }

/-- The uniform singular-block constant. -/
def CM : ℝ := ‖MLin 0‖ + ‖M0Lin‖ + ‖M1Lin‖

theorem CM_nonneg : 0 ≤ CM := by
  unfold CM; positivity

theorem Mc_eq_M_zero (x : ValueVec) : Mc x = M (0 : E3) x := by
  have h := M_affine (0 : E3) x
  simpa using h.symm

/-- **The uniform bound on the singular block over the unit sphere.** -/
theorem norm_M_le (w : sphere (0 : E3) 1) (x : ValueVec) : ‖M (w : E3) x‖ ≤ CM * ‖x‖ := by
  have haff : M (w : E3) x = M (0 : E3) x + (w : E3) 0 • M0 x + (w : E3) 1 • M1 x := by
    rw [M_affine (w : E3) x, Mc_eq_M_zero]
  have h0 : ‖M (0 : E3) x‖ ≤ ‖MLin 0‖ * ‖x‖ := (MLin 0).le_opNorm x
  have h1 : ‖M0 x‖ ≤ ‖M0Lin‖ * ‖x‖ := M0Lin.le_opNorm x
  have h2 : ‖M1 x‖ ≤ ‖M1Lin‖ * ‖x‖ := M1Lin.le_opNorm x
  have ha0 : ‖(w : E3) 0 • M0 x‖ ≤ ‖M0Lin‖ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |(w : E3) 0| * ‖M0 x‖ ≤ 1 * ‖M0 x‖ :=
          mul_le_mul_of_nonneg_right (abs_coord_le_one w 0) (norm_nonneg _)
      _ = ‖M0 x‖ := one_mul _
      _ ≤ ‖M0Lin‖ * ‖x‖ := h1
  have ha1 : ‖(w : E3) 1 • M1 x‖ ≤ ‖M1Lin‖ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |(w : E3) 1| * ‖M1 x‖ ≤ 1 * ‖M1 x‖ :=
          mul_le_mul_of_nonneg_right (abs_coord_le_one w 1) (norm_nonneg _)
      _ = ‖M1 x‖ := one_mul _
      _ ≤ ‖M1Lin‖ * ‖x‖ := h2
  calc ‖M (w : E3) x‖ ≤ ‖M (0 : E3) x + (w : E3) 0 • M0 x‖ + ‖(w : E3) 1 • M1 x‖ := by
        rw [haff]; exact norm_add_le _ _
    _ ≤ (‖M (0 : E3) x‖ + ‖(w : E3) 0 • M0 x‖) + ‖(w : E3) 1 • M1 x‖ :=
        add_le_add_right (norm_add_le _ _) _
    _ ≤ (‖MLin 0‖ * ‖x‖ + ‖M0Lin‖ * ‖x‖) + ‖M1Lin‖ * ‖x‖ := by
        exact add_le_add (add_le_add h0 ha0) ha1
    _ = CM * ‖x‖ := by unfold CM; ring

theorem M_zero_vec (n : E3) : M n 0 = 0 := by
  have := KWSingular037.M_smul n 0 (0 : ValueVec)
  simpa using this

/-! ## 2. The common carrier contains the original supports -/

theorem subset_saturate089 (K : Set SpatialPoint) : K ⊆ KWSupport082.saturate082 K := by
  intro z hz
  refine ⟨(0, z), ⟨⟨le_refl (0 : ℝ), by positivity⟩, hz⟩, ?_⟩
  show KWActual070.rot070 (-(0 : ℝ)) z = z
  rw [neg_zero]
  exact KWProjectionConsumer081.rot070_zero081 z

theorem tsupport_fst_subset_K089 (p : Pair084) : tsupport (sliceValue p.1) ⊆ K084 p :=
  fun z hz => subset_saturate089 _ (Or.inl hz)

theorem tsupport_snd_subset_K089 (p : Pair084) : tsupport (sliceValue p.2) ⊆ K084 p :=
  fun z hz => subset_saturate089 _ (Or.inr hz)

/-! ## 3. The common collar -/

/-- A positive floor for the height on the common compact carrier. -/
theorem exists_height_floor089 (p : Pair084) (hp : PairCore084 p) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K084 p, c ≤ z 2 := by
  rcases Set.eq_empty_or_nonempty (K084 p) with hE | hNE
  · exact ⟨1, one_pos, fun z hz => absurd hz (by rw [hE]; exact fun h => h)⟩
  · obtain ⟨z₀, hz₀, hmin⟩ :=
      (KWCore084.isCompact_K084 p hp).exists_isMinOn hNE
        (Continuous.continuousOn (continuous_apply (2 : Fin 3)))
    refine ⟨z₀ 2, KWCore084.K084_subset_spatialH p hp hz₀, fun z hz => hmin hz⟩

theorem common_collar089 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : sphere (0 : E3) 1, (w : E3) 2 < δ →
      (V089 p.1 r w = 0 ∧ V089 p.2 r w = 0
        ∧ ∀ N : ℕ, V089 (Fejer084 N p).1 r w = 0 ∧ V089 (Fejer084 N p).2 r w = 0) := by
  obtain ⟨c, hc, hfloor⟩ := exists_height_floor089 p hp
  refine ⟨c / r, div_pos hc hr, fun w hw => ?_⟩
  have hoff : polarR r w ∉ K084 p := by
    intro hmem
    have h1 : c ≤ polarR r w 2 := hfloor _ hmem
    have h2 : polarR r w 2 = r * (w : E3) 2 := rfl
    rw [h2] at h1
    have : r * (w : E3) 2 < r * (c / r) := by
      exact (mul_lt_mul_left hr).mpr hw
    rw [mul_div_cancel₀ _ (ne_of_gt hr)] at this
    linarith
  refine ⟨?_, ?_, fun N => ⟨?_, ?_⟩⟩
  · exact valueOutput_eq_zero_of_nmem (fun h => hoff (tsupport_fst_subset_K089 p h))
  · exact valueOutput_eq_zero_of_nmem (fun h => hoff (tsupport_snd_subset_K089 p h))
  · exact valueOutput_eq_zero_of_nmem
      (fun h => hoff (KWFinal084.fejer_supportR084 N p hp h))
  · exact valueOutput_eq_zero_of_nmem
      (fun h => hoff (KWFinal084.fejer_supportI084 N p hp h))

/-! ## 4. The inverse-height transport -/

theorem Rst089_eq_zero (v : SliceCorrection) (r : ℝ) (w : sphere (0 : E3) 1)
    (h : V089 v r w = 0) : Rst089 v r w = 0 := by
  have h' : valueOutput v r w = 0 := h
  have hR0 : KWFull042.R042 (w : E3) (0 : ValueVec) = 0 := by
    have := KWActualRot077.R042_smul077 (w : E3) 0 (0 : ValueVec)
    simpa using this
  simp only [Rst089, h', M_zero_vec, smul_zero, hR0, add_zero]

/-- The pointwise Lipschitz estimate of the value-driven block OFF the collar. -/
theorem norm_Rst_sub_le (v v' : SliceCorrection) (r : ℝ) (w : sphere (0 : E3) 1)
    {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ (w : E3) 2) :
    ‖Rst089 v r w - Rst089 v' r w‖
      ≤ (δ⁻¹ * CM + 1) * ‖V089 v r w - V089 v' r w‖ := by
  have hw0 : (0 : ℝ) < (w : E3) 2 := lt_of_lt_of_le hδ hw
  have hMsub : M (w : E3) (valueOutput v r w) - M (w : E3) (valueOutput v' r w)
      = M (w : E3) (valueOutput v r w - valueOutput v' r w) := by
    have := KWSingular037.M_add (w : E3) (valueOutput v r w - valueOutput v' r w)
      (valueOutput v' r w)
    simp only [sub_add_cancel] at this
    rw [this]; abel
  have hRsub : KWFull042.R042 (w : E3) (valueOutput v r w)
      - KWFull042.R042 (w : E3) (valueOutput v' r w)
      = KWFull042.R042 (w : E3) (valueOutput v r w - valueOutput v' r w) := by
    have := KWActualRot077.R042_add077 (w : E3) (valueOutput v r w - valueOutput v' r w)
      (valueOutput v' r w)
    simp only [sub_add_cancel] at this
    rw [this]; abel
  have hsplit : Rst089 v r w - Rst089 v' r w
      = ((w : E3) 2)⁻¹ • M (w : E3) (valueOutput v r w - valueOutput v' r w)
        + KWFull042.R042 (w : E3) (valueOutput v r w - valueOutput v' r w) := by
    simp only [Rst089, ← hMsub, ← hRsub, smul_sub]
    abel
  have hM : ‖M (w : E3) (valueOutput v r w - valueOutput v' r w)‖
      ≤ CM * ‖valueOutput v r w - valueOutput v' r w‖ := norm_M_le w _
  have hR : ‖KWFull042.R042 (w : E3) (valueOutput v r w - valueOutput v' r w)‖
      ≤ ‖valueOutput v r w - valueOutput v' r w‖ :=
    KWRBound042.rBound042 (w : E3) (norm_coe_sphere w) _
  have hinv : ((w : E3) 2)⁻¹ ≤ δ⁻¹ := by
    have h1 : 1 / ((w : E3) 2) ≤ 1 / δ := one_div_le_one_div_of_le hδ hw
    simpa [one_div] using h1
  have hinv0 : (0 : ℝ) ≤ ((w : E3) 2)⁻¹ := le_of_lt (inv_pos.mpr hw0)
  calc ‖Rst089 v r w - Rst089 v' r w‖
      ≤ ‖((w : E3) 2)⁻¹ • M (w : E3) (valueOutput v r w - valueOutput v' r w)‖
        + ‖KWFull042.R042 (w : E3) (valueOutput v r w - valueOutput v' r w)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ = ((w : E3) 2)⁻¹ * ‖M (w : E3) (valueOutput v r w - valueOutput v' r w)‖
        + ‖KWFull042.R042 (w : E3) (valueOutput v r w - valueOutput v' r w)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv0]
    _ ≤ δ⁻¹ * (CM * ‖valueOutput v r w - valueOutput v' r w‖)
        + ‖valueOutput v r w - valueOutput v' r w‖ := by
        refine add_le_add ?_ hR
        exact mul_le_mul hinv hM (norm_nonneg _) (le_of_lt (inv_pos.mpr hδ))
    _ = (δ⁻¹ * CM + 1) * ‖V089 v r w - V089 v' r w‖ := by
        simp only [V089]; ring

/-- The pointwise bound of the value-driven block OFF the collar. -/
theorem norm_Rst_le (v : SliceCorrection) (r : ℝ) (w : sphere (0 : E3) 1)
    {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ (w : E3) 2) :
    ‖Rst089 v r w‖ ≤ (δ⁻¹ * CM + 1) * ‖V089 v r w‖ := by
  have hw0 : (0 : ℝ) < (w : E3) 2 := lt_of_lt_of_le hδ hw
  have hM := norm_M_le w (valueOutput v r w)
  have hR := KWRBound042.rBound042 (w : E3) (norm_coe_sphere w) (valueOutput v r w)
  have hinv : ((w : E3) 2)⁻¹ ≤ δ⁻¹ := by
    have h1 : 1 / ((w : E3) 2) ≤ 1 / δ := one_div_le_one_div_of_le hδ hw
    simpa [one_div] using h1
  have hinv0 : (0 : ℝ) ≤ ((w : E3) 2)⁻¹ := le_of_lt (inv_pos.mpr hw0)
  calc ‖Rst089 v r w‖
      ≤ ‖((w : E3) 2)⁻¹ • M (w : E3) (valueOutput v r w)‖
        + ‖KWFull042.R042 (w : E3) (valueOutput v r w)‖ := by
        simp only [Rst089]; exact norm_add_le _ _
    _ = ((w : E3) 2)⁻¹ * ‖M (w : E3) (valueOutput v r w)‖
        + ‖KWFull042.R042 (w : E3) (valueOutput v r w)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv0]
    _ ≤ δ⁻¹ * (CM * ‖valueOutput v r w‖) + ‖valueOutput v r w‖ :=
        add_le_add (mul_le_mul hinv hM (norm_nonneg _) (le_of_lt (inv_pos.mpr hδ))) hR
    _ = (δ⁻¹ * CM + 1) * ‖V089 v r w‖ := by simp only [V089]; ring

/-! ## 5. The two lane-B deliverables -/

theorem rest_unif089 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
    (hA1 : UnifTo089 (fun N w => V089 (Fejer084 N p).1 r w) (V089 p.1 r))
    (hA2 : UnifTo089 (fun N w => V089 (Fejer084 N p).2 r w) (V089 p.2 r)) :
    UnifTo089 (fun N w => Rst089 (Fejer084 N p).1 r w) (Rst089 p.1 r)
      ∧ UnifTo089 (fun N w => Rst089 (Fejer084 N p).2 r w) (Rst089 p.2 r) := by
  obtain ⟨δ, hδ, hcol⟩ := common_collar089 p hp r hr
  have hLpos : 0 < δ⁻¹ * CM + 1 := by
    have h0 : 0 ≤ δ⁻¹ * CM := mul_nonneg (le_of_lt (inv_pos.mpr hδ)) CM_nonneg
    linarith
  constructor
  · intro ε hε
    filter_upwards [hA1 (ε / (δ⁻¹ * CM + 1)) (div_pos hε hLpos)] with N hN w
    by_cases hw : (w : E3) 2 < δ
    · obtain ⟨h1, _, hf⟩ := hcol w hw
      rw [Rst089_eq_zero _ _ _ (hf N).1, Rst089_eq_zero _ _ _ h1]
      simpa using hε
    · push_neg at hw
      calc ‖Rst089 (Fejer084 N p).1 r w - Rst089 p.1 r w‖
          ≤ (δ⁻¹ * CM + 1) * ‖V089 (Fejer084 N p).1 r w - V089 p.1 r w‖ :=
            norm_Rst_sub_le _ _ r w hδ hw
        _ < (δ⁻¹ * CM + 1) * (ε / (δ⁻¹ * CM + 1)) :=
            (mul_lt_mul_left hLpos).mpr (hN w)
        _ = ε := by
            have hne : (δ⁻¹ * CM + 1) ≠ 0 := ne_of_gt hLpos
            have hδne : δ ≠ 0 := ne_of_gt hδ
            have hCMne : CM + δ ≠ 0 := by
              have h := CM_nonneg
              intro hc; linarith
            field_simp
            ring
  · intro ε hε
    filter_upwards [hA2 (ε / (δ⁻¹ * CM + 1)) (div_pos hε hLpos)] with N hN w
    by_cases hw : (w : E3) 2 < δ
    · obtain ⟨_, h2, hf⟩ := hcol w hw
      rw [Rst089_eq_zero _ _ _ (hf N).2, Rst089_eq_zero _ _ _ h2]
      simpa using hε
    · push_neg at hw
      calc ‖Rst089 (Fejer084 N p).2 r w - Rst089 p.2 r w‖
          ≤ (δ⁻¹ * CM + 1) * ‖V089 (Fejer084 N p).2 r w - V089 p.2 r w‖ :=
            norm_Rst_sub_le _ _ r w hδ hw
        _ < (δ⁻¹ * CM + 1) * (ε / (δ⁻¹ * CM + 1)) :=
            (mul_lt_mul_left hLpos).mpr (hN w)
        _ = ε := by
            have hne : (δ⁻¹ * CM + 1) ≠ 0 := ne_of_gt hLpos
            have hδne : δ ≠ 0 := ne_of_gt hδ
            have hCMne : CM + δ ≠ 0 := by
              have h := CM_nonneg
              intro hc; linarith
            field_simp
            ring

theorem rest_bound089 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ SupBound089 (Rst089 p.1 r) B ∧ SupBound089 (Rst089 p.2 r) B := by
  obtain ⟨δ, hδ, hcol⟩ := common_collar089 p hp r hr
  have hLpos : 0 < δ⁻¹ * CM + 1 := by
    have h0 : 0 ≤ δ⁻¹ * CM := mul_nonneg (le_of_lt (inv_pos.mpr hδ)) CM_nonneg
    linarith
  obtain ⟨B1, hB1⟩ := (isCompact_univ (X := sphere (0 : E3) 1)).exists_bound_of_continuousOn
    (Continuous.continuousOn (KWAngularCoreUnique.valueOutput_continuous hp.1 r))
  obtain ⟨B2, hB2⟩ := (isCompact_univ (X := sphere (0 : E3) 1)).exists_bound_of_continuousOn
    (Continuous.continuousOn (KWAngularCoreUnique.valueOutput_continuous hp.2 r))
  refine ⟨(δ⁻¹ * CM + 1) * (|B1| + |B2|), ?_, ?_, ?_⟩
  · exact mul_nonneg (le_of_lt hLpos) (by positivity)
  · intro w
    by_cases hw : (w : E3) 2 < δ
    · obtain ⟨h1, _, _⟩ := hcol w hw
      rw [Rst089_eq_zero _ _ _ h1, norm_zero]
      exact mul_nonneg (le_of_lt hLpos) (by positivity)
    · push_neg at hw
      have h := norm_Rst_le p.1 r w hδ hw
      have hv : ‖V089 p.1 r w‖ ≤ |B1| :=
        le_trans (hB1 w (Set.mem_univ w)) (le_abs_self B1)
      have : (δ⁻¹ * CM + 1) * ‖V089 p.1 r w‖ ≤ (δ⁻¹ * CM + 1) * (|B1| + |B2|) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hLpos)
        have : (0 : ℝ) ≤ |B2| := abs_nonneg B2
        linarith
      linarith
  · intro w
    by_cases hw : (w : E3) 2 < δ
    · obtain ⟨_, h2, _⟩ := hcol w hw
      rw [Rst089_eq_zero _ _ _ h2, norm_zero]
      exact mul_nonneg (le_of_lt hLpos) (by positivity)
    · push_neg at hw
      have h := norm_Rst_le p.2 r w hδ hw
      have hv : ‖V089 p.2 r w‖ ≤ |B2| :=
        le_trans (hB2 w (Set.mem_univ w)) (le_abs_self B2)
      have : (δ⁻¹ * CM + 1) * ‖V089 p.2 r w‖ ≤ (δ⁻¹ * CM + 1) * (|B1| + |B2|) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hLpos)
        have : (0 : ℝ) ≤ |B1| := abs_nonneg B1
        linarith
      linarith

end KWCollarB089
