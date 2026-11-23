import HordRouteAU4b1aSymbolTransport826

/-!
# HordCompactLocalIntegrability843 (`ORDINARY-HORD-ROUTEA-U4B1B-COMPACT-LOCAL-INTEGRABILITY-843-Lean`)

Formalization of Written 841 (`hord-localint-841-d89a9d` `PROOF.md`, §§2–4):
for any `u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam` (`lam < 1`) and any compact
`K ⊆ KWMW272.Slab`, the coordinate-transported periodic slab lift
`f := fun z => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u z)`
satisfies `MemLp f 2 (volume.restrict K)` and
`∀ j : Fin 4, IntegrableOn (fun z => fderiv ℝ f z (Pi.single j 1)) K volume`,
together with Corollary 4.2 discharging the compact-local antecedents of
`ImpCutRegStatements773.InteriorRegularity4Slab24` and `ImpCutRegH3FTC773.H3FTC` at the same `f`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped Classical Topology ENNReal ContDiff

namespace HordCompactLocalIntegrability843

/-! ## §2. Chart Agreement, Tangential Periodicity, and Coordinate Equivalence -/

/-- Proposition 2.1(1) (Written 841): `KWMW268.T268 k u` and `KWMW272.lift k u` agree pointwise
on the open chart cube `KWMW268.Q0box k`. -/
theorem T268_eq_lift_on_Q0box (k : ℕ) (u : KWMW268.MState k) :
    Set.EqOn (KWMW268.T268 k u) (KWMW272.lift k u) (KWMW268.Q0box k) := by
  intro q hq
  simp only [KWMW268.T268, KWMW268.TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hq,
    KWMW272.lift, dif_pos (KWMW268.Q0box_y hq)]

/-- Proposition 2.1(2) (Written 841): `fderiv ℝ (KWMW268.T268 k u)` and
`fderiv ℝ (KWMW272.lift k u)` agree at every point of the open chart cube `KWMW268.Q0box k`. -/
theorem fderiv_T268_eq_fderiv_lift_on_Q0box (k : ℕ) (u : KWMW268.MState k)
    {p : KWTargetPerturbation.Point} (hp : p ∈ KWMW268.Q0box k) :
    fderiv ℝ (KWMW268.T268 k u) p = fderiv ℝ (KWMW272.lift k u) p :=
  Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem
    ((KWL0321.Q0box_open k).mem_nhds hp) (T268_eq_lift_on_Q0box k u))

/-- Tangential lattice shift `tau k m = (2 a_k m_0, 2 a_k m_1, 2 a_k m_2, 0)` on `ℝ⁴`. -/
noncomputable def tau (k : ℕ) (m : Fin 3 → ℤ) : KWTargetPerturbation.Point :=
  fun i => if h : (i : ℕ) < 3 then (m ⟨i, h⟩ : ℝ) * (2 * KWMW268.a k) else 0

@[simp]
theorem tau_three (k : ℕ) (m : Fin 3 → ℤ) : tau k m 3 = 0 := by
  unfold tau
  exact dif_neg (by decide)

@[simp]
theorem tau_castSucc (k : ℕ) (m : Fin 3 → ℤ) (j : Fin 3) :
    tau k m (Fin.castSucc j) = (m j : ℝ) * (2 * KWMW268.a k) := by
  simp [tau, j.isLt]

/-- Adding an integer multiple of the period `2 * KWMW268.a k` leaves the `AddCircle` class invariant. -/
theorem addCircle_add_int_mul_period (k : ℕ) (x : ℝ) (n : ℤ) :
    ((x + (n : ℝ) * (2 * KWMW268.a k) : ℝ) : AddCircle (2 * KWMW268.a k)) =
      (x : AddCircle (2 * KWMW268.a k)) :=
  (QuotientAddGroup.eq_iff_sub_mem).2
    (AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [zsmul_eq_mul]; ring⟩)

/-- `KWMW268.proj k` is invariant under tangential lattice shifts `tau k m`. -/
theorem proj_add_tau (k : ℕ) (p : KWTargetPerturbation.Point) (m : Fin 3 → ℤ)
    (h1 : (p + tau k m) 3 ∈ Icc (0 : ℝ) 4) (h2 : p 3 ∈ Icc (0 : ℝ) 4) :
    KWMW268.proj k (p + tau k m) h1 = KWMW268.proj k p h2 := by
  refine Prod.ext (funext fun j => ?_) (Subtype.ext ?_)
  · simp only [KWMW268.proj, Pi.add_apply, tau_castSucc]
    exact addCircle_add_int_mul_period k (p (Fin.castSucc j)) (m j)
  · simp only [KWMW268.proj, Pi.add_apply, tau_three, add_zero]

/-- Proposition 2.2(1) (Written 841): `KWMW272.lift k u` is invariant under `+ tau k m`. -/
theorem lift_add_tau (k : ℕ) (u : KWMW268.MState k) (m : Fin 3 → ℤ)
    (p : KWTargetPerturbation.Point) :
    KWMW272.lift k u (p + tau k m) = KWMW272.lift k u p := by
  have h3 : (p + tau k m) 3 = p 3 := by simp [Pi.add_apply, tau_three]
  by_cases hp : p 3 ∈ Icc (0 : ℝ) 4
  · have hp' : (p + tau k m) 3 ∈ Icc (0 : ℝ) 4 := by rwa [h3]
    rw [KWMW272.lift, dif_pos hp', KWMW272.lift, dif_pos hp, proj_add_tau k p m hp' hp]
  · have hp' : (p + tau k m) 3 ∉ Icc (0 : ℝ) 4 := by rwa [h3]
    rw [KWMW272.lift, dif_neg hp', KWMW272.lift, dif_neg hp]

/-- Proposition 2.2(1') (Written 841): `KWMW272.lift k u` is invariant under `- tau k m`. -/
theorem lift_sub_tau (k : ℕ) (u : KWMW268.MState k) (m : Fin 3 → ℤ)
    (z : KWTargetPerturbation.Point) :
    KWMW272.lift k u (z - tau k m) = KWMW272.lift k u z := by
  have h := lift_add_tau k u m (z - tau k m)
  rw [sub_add_cancel] at h
  exact h.symm

/-- Proposition 2.2(2) (Written 841): `fderiv ℝ (KWMW272.lift k u)` is invariant under `+ tau k m`. -/
theorem fderiv_lift_add_tau (k : ℕ) (u : KWMW268.MState k) (m : Fin 3 → ℤ)
    (p : KWTargetPerturbation.Point) :
    fderiv ℝ (KWMW272.lift k u) (p + tau k m) = fderiv ℝ (KWMW272.lift k u) p := by
  have hfun : (fun x => KWMW272.lift k u (x + tau k m)) = KWMW272.lift k u :=
    funext (lift_add_tau k u m)
  have hd : fderiv ℝ (fun x => KWMW272.lift k u (x + tau k m)) p =
      fderiv ℝ (KWMW272.lift k u) p :=
    congrArg (fun g => fderiv ℝ g p) hfun
  rwa [fderiv_comp_add_right] at hd

/-- Proposition 2.2(2') (Written 841): `fderiv ℝ (KWMW272.lift k u)` is invariant under `- tau k m`. -/
theorem fderiv_lift_sub_tau (k : ℕ) (u : KWMW268.MState k) (m : Fin 3 → ℤ)
    (z : KWTargetPerturbation.Point) :
    fderiv ℝ (KWMW272.lift k u) (z - tau k m) = fderiv ℝ (KWMW272.lift k u) z := by
  have h := fderiv_lift_add_tau k u m (z - tau k m)
  rw [sub_add_cancel] at h
  exact h.symm

/-- Operator norm of `e24` as a continuous linear map `State →L[ℝ] E24`. -/
noncomputable def opNormE24 : ℝ :=
  ‖(HordRouteAU4b1aSymbolTransport826.e24 :
      KWA1BackgroundInteraction.State →L[ℝ] HordRouteAU4b1aSymbolTransport826.E24)‖

theorem opNormE24_nonneg : 0 ≤ opNormE24 := norm_nonneg _

/-- Proposition 2.3(1) (Written 841): `fderiv ℝ (e24 ∘ lift k u)` factors through `(e24 : State →L[ℝ] E24)`. -/
theorem fderiv_e24_lift (k : ℕ) (u : KWMW268.MState k) (z : KWTargetPerturbation.Point) :
    fderiv ℝ (fun w => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u w)) z =
      (HordRouteAU4b1aSymbolTransport826.e24 :
          KWA1BackgroundInteraction.State →L[ℝ] HordRouteAU4b1aSymbolTransport826.E24).comp
        (fderiv ℝ (KWMW272.lift k u) z) :=
  HordRouteAU4b1aSymbolTransport826.e24.comp_fderiv

/-- Proposition 2.3(2) (Written 841): squared norm bound under `e24`. -/
theorem norm_e24_sq_le (v : KWA1BackgroundInteraction.State) :
    ‖HordRouteAU4b1aSymbolTransport826.e24 v‖ ^ 2 ≤ opNormE24 ^ 2 * ‖v‖ ^ 2 := by
  have hle : ‖HordRouteAU4b1aSymbolTransport826.e24 v‖ ≤ opNormE24 * ‖v‖ :=
    ContinuousLinearMap.le_opNorm
      (HordRouteAU4b1aSymbolTransport826.e24 :
        KWA1BackgroundInteraction.State →L[ℝ] HordRouteAU4b1aSymbolTransport826.E24) v
  have h0 : 0 ≤ ‖HordRouteAU4b1aSymbolTransport826.e24 v‖ := norm_nonneg _
  nlinarith [mul_self_le_mul_self h0 hle]

/-- Proposition 2.3(3) (Written 841): directional derivative squared norm bound under `e24`. -/
theorem norm_fderiv_e24_lift_sq_le (k : ℕ) (u : KWMW268.MState k)
    (z : KWTargetPerturbation.Point) (j : Fin 4) :
    ‖fderiv ℝ (fun w => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u w))
        z (Pi.single j 1)‖ ^ 2 ≤
      opNormE24 ^ 2 * ‖fderiv ℝ (KWMW272.lift k u) z (Pi.single j 1)‖ ^ 2 := by
  rw [fderiv_e24_lift, ContinuousLinearMap.comp_apply]
  exact norm_e24_sq_le _

/-- Invariance of `e24 (lift k u z)` under `- tau k m`. -/
theorem e24_lift_sub_tau (k : ℕ) (u : KWMW268.MState k) (m : Fin 3 → ℤ)
    (z : KWTargetPerturbation.Point) :
    HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u (z - tau k m)) =
      HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u z) := by
  rw [lift_sub_tau]

/-- Invariance of `fderiv ℝ (fun w => e24 (lift k u w))` under `- tau k m`. -/
theorem fderiv_e24_lift_sub_tau (k : ℕ) (u : KWMW268.MState k) (m : Fin 3 → ℤ)
    (z : KWTargetPerturbation.Point) (j : Fin 4) :
    fderiv ℝ (fun w => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u w))
        (z - tau k m) (Pi.single j 1) =
      fderiv ℝ (fun w => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u w))
        z (Pi.single j 1) := by
  rw [fderiv_e24_lift, fderiv_e24_lift, fderiv_lift_sub_tau]

/-! ## §3. Compact Height Separation, Finite Translated-Cell Cover, and Weighted Energy Bounds -/

/-- Proposition 3.1 (Written 841): any compact subset `K ⊆ KWMW272.Slab` is separated from the slab
boundaries `y = 0` and `y = 4` by a positive height margin `δ ∈ (0, 1]`. -/
theorem compact_slab_height_margin {K : Set KWTargetPerturbation.Point}
    (hK : IsCompact K) (hKU : K ⊆ KWMW272.Slab) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z ∈ K, δ ≤ z 3 ∧ z 3 ≤ 4 - δ := by
  by_cases hKne : K.Nonempty
  · let g : KWTargetPerturbation.Point → ℝ := fun z => min (z 3) (4 - z 3)
    have hg : ContinuousOn g K :=
      ((continuous_apply 3).min (continuous_const.sub (continuous_apply 3))).continuousOn
    obtain ⟨z0, hz0K, hz0min⟩ := hK.exists_isMinOn hKne hg
    have hz0S := hKU hz0K
    have hg0 : 0 < g z0 := lt_min hz0S.1 (by linarith [hz0S.2])
    refine ⟨min 1 (g z0), lt_min one_pos hg0, min_le_left _ _, fun z hz => ?_⟩
    have hle : min 1 (g z0) ≤ g z := (min_le_right 1 (g z0)).trans (isMinOn_iff.mp hz0min z hz)
    have h1 : min 1 (g z0) ≤ z 3 := hle.trans (min_le_left _ _)
    have h2 : min 1 (g z0) ≤ 4 - z 3 := hle.trans (min_le_right _ _)
    exact ⟨h1, by linarith⟩
  · refine ⟨1, one_pos, le_rfl, fun z hz => False.elim (hKne ⟨z, hz⟩)⟩

/-- Tangential coordinate bound on a compact set `K ⊆ ℝ⁴`. -/
theorem compact_coord_bound {K : Set KWTargetPerturbation.Point} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ K, ∀ j : Fin 3, |z (Fin.castSucc j)| ≤ R := by
  by_cases hKne : K.Nonempty
  · let g : KWTargetPerturbation.Point → ℝ := fun z => ∑ j : Fin 3, |z (Fin.castSucc j)|
    have hg : Continuous g :=
      continuous_finset_sum _ fun j _ => (continuous_apply (Fin.castSucc j)).abs
    obtain ⟨z0, hz0K, hz0max⟩ := hK.exists_isMaxOn hKne hg.continuousOn
    refine ⟨g z0, Finset.sum_nonneg fun j _ => abs_nonneg _, fun z hz j => ?_⟩
    have h1 : |z (Fin.castSucc j)| ≤ g z :=
      Finset.single_le_sum (f := fun i : Fin 3 => |z (Fin.castSucc i)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    exact h1.trans (isMaxOn_iff.mp hz0max z hz)
  · refine ⟨0, le_rfl, fun z hz _ => False.elim (hKne ⟨z, hz⟩)⟩

/-- Height-truncated interior chart cube `Q0_k × [δ, 4 - δ]`. -/
noncomputable def Q0boxDelta (k : ℕ) (δ : ℝ) : Set KWTargetPerturbation.Point :=
  {p | (∀ j : Fin 3, -KWMW268.a k < p (Fin.castSucc j) ∧ p (Fin.castSucc j) < KWMW268.a k) ∧
    δ ≤ p 3 ∧ p 3 ≤ 4 - δ}

/-- Translated interior chart cell `Q0boxDelta k δ + tau k m`. -/
noncomputable def cellDelta (k : ℕ) (δ : ℝ) (m : Fin 3 → ℤ) : Set KWTargetPerturbation.Point :=
  (fun z => z - tau k m) ⁻¹' Q0boxDelta k δ

/-- Tangential seam hyperplane `{z | z_j = 2 a_k n - a_k}`. -/
noncomputable def seamPlane (k : ℕ) (j : Fin 3) (n : ℤ) : Set KWTargetPerturbation.Point :=
  {z | z (Fin.castSucc j) = (n : ℝ) * (2 * KWMW268.a k) - KWMW268.a k}

/-- Finite index box `[-M, M]³ ⊂ ℤ³`. -/
noncomputable def indexBox (M : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(M : ℤ)) (M : ℤ))

/-- Finite union of seam hyperplanes indexed by `j : Fin 3` and `n ∈ [-M, M]`. -/
noncomputable def seamBox (k : ℕ) (M : ℕ) : Set KWTargetPerturbation.Point :=
  ⋃ j : Fin 3, ⋃ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), seamPlane k j n

/-- Lattice cell index `m_j(z) = ⌊(z_j + a_k) / (2 a_k)⌋`. -/
noncomputable def cellIdx (k : ℕ) (z : KWTargetPerturbation.Point) : Fin 3 → ℤ :=
  fun j => ⌊(z (Fin.castSucc j) + KWMW268.a k) / (2 * KWMW268.a k)⌋

theorem Q0boxDelta_subset_Q0box (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Q0boxDelta k δ ⊆ KWMW268.Q0box k :=
  fun _ hp => ⟨hp.1, lt_of_lt_of_le hδ hp.2.1, lt_of_le_of_lt hp.2.2 (by linarith)⟩

theorem measurableSet_Q0boxDelta (k : ℕ) (δ : ℝ) : MeasurableSet (Q0boxDelta k δ) := by
  have h : Q0boxDelta k δ =
      (⋂ j : Fin 3, ({p : KWTargetPerturbation.Point | -KWMW268.a k < p (Fin.castSucc j)} ∩
        {p | p (Fin.castSucc j) < KWMW268.a k})) ∩
      ({p : KWTargetPerturbation.Point | δ ≤ p 3} ∩ {p | p 3 ≤ 4 - δ}) := by
    ext p; simp only [Q0boxDelta, mem_setOf_eq, mem_inter_iff, mem_iInter]
  rw [h]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j => MeasurableSet.inter ?_ ?_)
    (MeasurableSet.inter ?_ ?_)
  · exact (isOpen_lt continuous_const (continuous_apply _)).measurableSet
  · exact (isOpen_lt (continuous_apply _) continuous_const).measurableSet
  · exact (isClosed_le continuous_const (continuous_apply _)).measurableSet
  · exact (isClosed_le (continuous_apply _) continuous_const).measurableSet

theorem measurableSet_cellDelta (k : ℕ) (δ : ℝ) (m : Fin 3 → ℤ) :
    MeasurableSet (cellDelta k δ m) :=
  (measurable_id.sub measurable_const) (measurableSet_Q0boxDelta k δ)

/-- Proposition 3.2(2a) (Written 841): each coordinate seam hyperplane has Lebesgue measure zero. -/
theorem volume_seamPlane_zero (k : ℕ) (j : Fin 3) (n : ℤ) :
    volume (seamPlane k j n) = 0 := by
  change (volume : Measure (Fin 4 → ℝ))
    {z : Fin 4 → ℝ | z (Fin.castSucc j) = (n : ℝ) * (2 * KWMW268.a k) - KWMW268.a k} = 0
  rw [MeasureTheory.volume_pi]
  haveI : NoAtoms ((fun _ : Fin 4 => (volume : Measure ℝ)) (Fin.castSucc j)) := inferInstance
  exact Measure.pi_hyperplane (fun _ : Fin 4 => (volume : Measure ℝ)) (Fin.castSucc j)
    ((n : ℝ) * (2 * KWMW268.a k) - KWMW268.a k)

/-- Proposition 3.2(2b) (Written 841): any finite union of seam hyperplanes has Lebesgue measure zero. -/
theorem volume_seamBox_zero (k : ℕ) (M : ℕ) : volume (seamBox k M) = 0 := by
  unfold seamBox
  refine measure_iUnion_null_iff.2 fun j => ?_
  exact (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun n _ =>
    volume_seamPlane_zero k j n

/-- Floor bounds for `cellIdx k z j`: the shifted coordinate lies in `[-a_k, a_k)`. -/
theorem cellIdx_shifted_mem_Ico (k : ℕ) (z : KWTargetPerturbation.Point) (j : Fin 3) :
    -KWMW268.a k ≤ (z - tau k (cellIdx k z)) (Fin.castSucc j) ∧
      (z - tau k (cellIdx k z)) (Fin.castSucc j) < KWMW268.a k := by
  have ha : 0 < 2 * KWMW268.a k := by linarith [KWMW268.a_pos k]
  have hlo : ((cellIdx k z j : ℤ) : ℝ) * (2 * KWMW268.a k) ≤ z (Fin.castSucc j) + KWMW268.a k :=
    (le_div_iff₀ ha).mp (Int.floor_le ((z (Fin.castSucc j) + KWMW268.a k) / (2 * KWMW268.a k)))
  have hhi : z (Fin.castSucc j) + KWMW268.a k <
      (((cellIdx k z j : ℤ) : ℝ) + 1) * (2 * KWMW268.a k) :=
    (div_lt_iff₀ ha).mp
      (Int.lt_floor_add_one ((z (Fin.castSucc j) + KWMW268.a k) / (2 * KWMW268.a k)))
  simp only [Pi.sub_apply, tau_castSucc]
  constructor <;> linarith

/-- Proposition 3.2(1) (Written 841): every compact `K ⊆ KWMW272.Slab` with height window `[δ, 4 - δ]`
is covered by a finite union of translated interior chart cells `cellDelta k δ m` (`m ∈ indexBox M`)
together with the null seam union `seamBox k M`. -/
theorem compact_subset_biUnion_cellDelta_union_seamBox (k : ℕ) {K : Set KWTargetPerturbation.Point}
    (hK : IsCompact K) {δ : ℝ} (hδK : ∀ z ∈ K, δ ≤ z 3 ∧ z 3 ≤ 4 - δ) :
    ∃ M : ℕ, K ⊆ (⋃ m ∈ indexBox M, cellDelta k δ m) ∪ seamBox k M := by
  obtain ⟨R, hR0, hRK⟩ := compact_coord_bound hK
  have ha : 0 < 2 * KWMW268.a k := by linarith [KWMW268.a_pos k]
  let M : ℕ := ⌈(R + KWMW268.a k) / (2 * KWMW268.a k)⌉₊ + 1
  refine ⟨M, fun z hz => ?_⟩
  have hM_ge : (R + KWMW268.a k) / (2 * KWMW268.a k) ≤ (M : ℝ) := by
    have h1 : (R + KWMW268.a k) / (2 * KWMW268.a k) ≤
        (⌈(R + KWMW268.a k) / (2 * KWMW268.a k)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(R + KWMW268.a k) / (2 * KWMW268.a k)⌉₊ : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.le_succ _
    exact h1.trans h2
  have hm_mem : ∀ j : Fin 3, cellIdx k z j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro j
    have hzj := abs_le.mp (hRK z hz j)
    rw [Finset.mem_Icc]
    constructor
    · apply Int.le_floor.mpr
      have hnum : -(R + KWMW268.a k) ≤ z (Fin.castSucc j) + KWMW268.a k := by linarith [hzj.1]
      have hdiv : -((R + KWMW268.a k) / (2 * KWMW268.a k)) ≤
          (z (Fin.castSucc j) + KWMW268.a k) / (2 * KWMW268.a k) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hnum ha.le
      have hcast : ((-(M : ℤ) : ℤ) : ℝ) = -(M : ℝ) := by push_cast; ring
      rw [hcast]
      linarith
    · have hnum : z (Fin.castSucc j) + KWMW268.a k ≤ R + KWMW268.a k := by linarith [hzj.2]
      have hdiv : (z (Fin.castSucc j) + KWMW268.a k) / (2 * KWMW268.a k) ≤ (M : ℝ) :=
        (div_le_div_of_nonneg_right hnum ha.le).trans hM_ge
      have hfl : ((cellIdx k z j : ℤ) : ℝ) ≤ ((M : ℤ) : ℝ) := by
        have := (Int.floor_le ((z (Fin.castSucc j) + KWMW268.a k) / (2 * KWMW268.a k))).trans hdiv
        simpa using this
      exact Int.cast_le.mp hfl
  by_cases hseam : z ∈ seamBox k M
  · exact Or.inr hseam
  · refine Or.inl (mem_biUnion (Fintype.mem_piFinset.mpr hm_mem) ?_)
    show z - tau k (cellIdx k z) ∈ Q0boxDelta k δ
    refine ⟨fun j => ?_, ?_⟩
    · have hIco := cellIdx_shifted_mem_Ico k z j
      refine ⟨?_, hIco.2⟩
      rcases eq_or_lt_of_le hIco.1 with heq | hlt
      · exfalso
        apply hseam
        refine mem_iUnion.mpr ⟨j, mem_biUnion (hm_mem j) ?_⟩
        show z (Fin.castSucc j) = (cellIdx k z j : ℝ) * (2 * KWMW268.a k) - KWMW268.a k
        simp only [Pi.sub_apply, tau_castSucc] at heq
        linarith
      · exact hlt
    · simp only [Pi.sub_apply, tau_three, sub_zero]
      exact hδK z hz

/-- Proposition 3.3(1) (Written 841): on `[δ, 4 - δ]` (`0 < δ ≤ 1`), the one-sided weight satisfies
`δ ≤ KWOneSided419.rS1 y ≤ 4`. -/
theorem rS1_bounds_on_window {δ y : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy1 : δ ≤ y) (hy2 : y ≤ 4 - δ) :
    δ ≤ KWOneSided419.rS1 y ∧ KWOneSided419.rS1 y ≤ 4 := by
  refine ⟨?_, KWOneSided419.rS1_le4 (by linarith) (by linarith)⟩
  rcases le_or_lt y 1 with hle1 | hgt1
  · rw [KWOneSided419.rS1_lo hle1]
    exact hy1
  · exact hδ1.trans (KWOneSided419.rS1_ge_one hgt1.le)

/-- Positive lower bound `c_0(lam, δ) := min (δ ^ (-2 * lam - 1)) (4 ^ (-2 * lam - 1))`
for the outer weight factor `rS1(y) ^ (-2 * lam - 1)` on `[δ, 4 - δ]`. -/
noncomputable def weightMin (lam δ : ℝ) : ℝ :=
  min (δ ^ (-2 * lam - 1)) ((4 : ℝ) ^ (-2 * lam - 1))

theorem weightMin_pos (lam : ℝ) {δ : ℝ} (hδ : 0 < δ) : 0 < weightMin lam δ :=
  lt_min (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos (by norm_num) _)

/-- Proposition 3.3(1') (Written 841): `weightMin lam δ ≤ KWOneSided419.rS1 y ^ (-2 * lam - 1)`
for all `y ∈ [δ, 4 - δ]` and all `lam : ℝ` (regardless of the sign of `-2 * lam - 1`). -/
theorem weightMin_le_rS1_rpow (lam : ℝ) {δ y : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy1 : δ ≤ y) (hy2 : y ≤ 4 - δ) :
    weightMin lam δ ≤ KWOneSided419.rS1 y ^ (-2 * lam - 1) := by
  have hr := rS1_bounds_on_window hδ hδ1 hy1 hy2
  unfold weightMin
  rcases le_or_gt 0 (-2 * lam - 1) with hexp | hexp
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow hδ.le hr.1 hexp)
  · exact (min_le_right _ _).trans
      (Real.rpow_le_rpow_of_nonpos (hδ.trans_le hr.1) hr.2 hexp.le)

/-- Nonnegativity of `scaledJetW rS1`. -/
theorem scaledJetW_rS1_nonneg (k : ℕ) (u : KWMW268.MState k) (p : KWTargetPerturbation.Point) :
    0 ≤ KWOneSided419.scaledJetW KWOneSided419.rS1 (KWMW268.T268 k u) p :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Nonnegativity of `weightedDensityW rS1` on `Q0box k`. -/
theorem weightedDensityW_rS1_nonneg (k : ℕ) (lam : ℝ) (u : KWMW268.MState k)
    {p : KWTargetPerturbation.Point} (hp : p ∈ KWMW268.Q0box k) :
    0 ≤ KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p :=
  mul_nonneg (Real.rpow_nonneg (KWOneSided419.rS1_pos hp.2.1).le _) (scaledJetW_rS1_nonneg k u p)

/-- Proposition 3.3(2a) (Written 841): uncancelled value-term lower bound on `Q0boxDelta k δ`. -/
theorem weightMin_mul_norm_T268_sq_le_weightedDensityW (k : ℕ) (lam : ℝ) (u : KWMW268.MState k)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {p : KWTargetPerturbation.Point}
    (hp : p ∈ Q0boxDelta k δ) :
    weightMin lam δ * ‖KWMW268.T268 k u p‖ ^ 2 ≤
      KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p := by
  have hw := weightMin_le_rS1_rpow lam hδ hδ1 hp.2.1 hp.2.2
  have hj : ‖KWMW268.T268 k u p‖ ^ 2 ≤
      KWOneSided419.scaledJetW KWOneSided419.rS1 (KWMW268.T268 k u) p :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hw0 : 0 ≤ weightMin lam δ := (weightMin_pos lam hδ).le
  calc weightMin lam δ * ‖KWMW268.T268 k u p‖ ^ 2
    _ ≤ weightMin lam δ * KWOneSided419.scaledJetW KWOneSided419.rS1 (KWMW268.T268 k u) p :=
        mul_le_mul_of_nonneg_left hj hw0
    _ ≤ KWOneSided419.rS1 (p 3) ^ (-2 * lam - 1) *
          KWOneSided419.scaledJetW KWOneSided419.rS1 (KWMW268.T268 k u) p :=
        mul_le_mul_of_nonneg_right hw (scaledJetW_rS1_nonneg k u p)

/-- Proposition 3.3(2b) (Written 841): uncancelled derivative-term lower bound on `Q0boxDelta k δ`. -/
theorem weightMin_mul_delta_sq_mul_norm_fderiv_T268_sq_le_weightedDensityW (k : ℕ) (lam : ℝ)
    (u : KWMW268.MState k) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {p : KWTargetPerturbation.Point} (hp : p ∈ Q0boxDelta k δ) (j : Fin 4) :
    (weightMin lam δ * δ ^ 2) * ‖fderiv ℝ (KWMW268.T268 k u) p (Pi.single j 1)‖ ^ 2 ≤
      KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p := by
  have hr := (rS1_bounds_on_window hδ hδ1 hp.2.1 hp.2.2).1
  have hrpos : 0 < KWOneSided419.rS1 (p 3) := lt_of_lt_of_le hδ hr
  have hw := weightMin_le_rS1_rpow lam hδ hδ1 hp.2.1 hp.2.2
  have hsmul : ‖KWOneSided419.rS1 (p 3) • fderiv ℝ (KWMW268.T268 k u) p (Pi.single j 1)‖ ^ 2 =
      KWOneSided419.rS1 (p 3) ^ 2 * ‖fderiv ℝ (KWMW268.T268 k u) p (Pi.single j 1)‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, mul_pow]
  have hterm : δ ^ 2 * ‖fderiv ℝ (KWMW268.T268 k u) p (Pi.single j 1)‖ ^ 2 ≤
      KWOneSided419.scaledJetW KWOneSided419.rS1 (KWMW268.T268 k u) p := by
    have hdsq : δ ^ 2 ≤ KWOneSided419.rS1 (p 3) ^ 2 := by
      nlinarith [mul_self_le_mul_self hδ.le hr]
    have h1 : δ ^ 2 * ‖fderiv ℝ (KWMW268.T268 k u) p (Pi.single j 1)‖ ^ 2 ≤
        ‖KWOneSided419.rS1 (p 3) • fderiv ℝ (KWMW268.T268 k u) p (Pi.single j 1)‖ ^ 2 := by
      rw [hsmul]
      exact mul_le_mul_of_nonneg_right hdsq (sq_nonneg _)
    have h2 : ‖KWOneSided419.rS1 (p 3) • fderiv ℝ (KWMW268.T268 k u) p (Pi.single j 1)‖ ^ 2 ≤
        ∑ axis : Fin 4,
          ‖KWOneSided419.rS1 (p 3) • fderiv ℝ (KWMW268.T268 k u) p (Pi.single axis 1)‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun axis : Fin 4 =>
          ‖KWOneSided419.rS1 (p 3) • fderiv ℝ (KWMW268.T268 k u) p (Pi.single axis 1)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    exact (h1.trans h2).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hw0 : 0 ≤ weightMin lam δ := (weightMin_pos lam hδ).le
  calc (weightMin lam δ * δ ^ 2) * ‖fderiv ℝ (KWMW268.T268 k u) p (Pi.single j 1)‖ ^ 2
    _ = weightMin lam δ * (δ ^ 2 * ‖fderiv ℝ (KWMW268.T268 k u) p (Pi.single j 1)‖ ^ 2) := by
        ring
    _ ≤ weightMin lam δ * KWOneSided419.scaledJetW KWOneSided419.rS1 (KWMW268.T268 k u) p :=
        mul_le_mul_of_nonneg_left hterm hw0
    _ ≤ KWOneSided419.rS1 (p 3) ^ (-2 * lam - 1) *
          KWOneSided419.scaledJetW KWOneSided419.rS1 (KWMW268.T268 k u) p :=
        mul_le_mul_of_nonneg_right hw (scaledJetW_rS1_nonneg k u p)

/-- Pointwise bound for `‖e24 (lift k u p)‖ ^ 2` on `Q0boxDelta k δ` in terms of `weightedDensityW`. -/
theorem norm_e24_lift_sq_le_weightedDensityW_on_Q0boxDelta (k : ℕ) (lam : ℝ) (u : KWMW268.MState k)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {p : KWTargetPerturbation.Point}
    (hp : p ∈ Q0boxDelta k δ) :
    ‖HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u p)‖ ^ 2 ≤
      (opNormE24 ^ 2 / weightMin lam δ) *
        KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p := by
  have hpQ : p ∈ KWMW268.Q0box k := Q0boxDelta_subset_Q0box k hδ hp
  have heq : KWMW272.lift k u p = KWMW268.T268 k u p := (T268_eq_lift_on_Q0box k u hpQ).symm
  have hwpos : 0 < weightMin lam δ := weightMin_pos lam hδ
  have hdens := weightMin_mul_norm_T268_sq_le_weightedDensityW k lam u hδ hδ1 hp
  have hnorm : ‖KWMW268.T268 k u p‖ ^ 2 ≤
      (KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p) /
        weightMin lam δ := by
    rw [le_div_iff₀ hwpos]
    linarith
  calc ‖HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u p)‖ ^ 2
    _ = ‖HordRouteAU4b1aSymbolTransport826.e24 (KWMW268.T268 k u p)‖ ^ 2 := by rw [heq]
    _ ≤ opNormE24 ^ 2 * ‖KWMW268.T268 k u p‖ ^ 2 := norm_e24_sq_le _
    _ ≤ opNormE24 ^ 2 *
          ((KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p) /
            weightMin lam δ) :=
        mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
    _ = (opNormE24 ^ 2 / weightMin lam δ) *
          KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p := by
        ring

/-- Pointwise bound for `‖fderiv ℝ (e24 ∘ lift k u) p (Pi.single j 1)‖ ^ 2` on `Q0boxDelta k δ`
in terms of `weightedDensityW`. -/
theorem norm_fderiv_e24_lift_sq_le_weightedDensityW_on_Q0boxDelta (k : ℕ) (lam : ℝ)
    (u : KWMW268.MState k) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {p : KWTargetPerturbation.Point} (hp : p ∈ Q0boxDelta k δ) (j : Fin 4) :
    ‖fderiv ℝ (fun w => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u w))
        p (Pi.single j 1)‖ ^ 2 ≤
      (opNormE24 ^ 2 / (weightMin lam δ * δ ^ 2)) *
        KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p := by
  have hpQ : p ∈ KWMW268.Q0box k := Q0boxDelta_subset_Q0box k hδ hp
  have hfeq : fderiv ℝ (KWMW272.lift k u) p = fderiv ℝ (KWMW268.T268 k u) p :=
    (fderiv_T268_eq_fderiv_lift_on_Q0box k u hpQ).symm
  have hwpos : 0 < weightMin lam δ * δ ^ 2 := mul_pos (weightMin_pos lam hδ) (sq_pos_of_pos hδ)
  have hdens := weightMin_mul_delta_sq_mul_norm_fderiv_T268_sq_le_weightedDensityW
    k lam u hδ hδ1 hp j
  have hnorm : ‖fderiv ℝ (KWMW268.T268 k u) p (Pi.single j 1)‖ ^ 2 ≤
      (KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p) /
        (weightMin lam δ * δ ^ 2) := by
    rw [le_div_iff₀ hwpos]
    linarith
  calc ‖fderiv ℝ (fun w => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u w))
          p (Pi.single j 1)‖ ^ 2
    _ ≤ opNormE24 ^ 2 * ‖fderiv ℝ (KWMW272.lift k u) p (Pi.single j 1)‖ ^ 2 :=
        norm_fderiv_e24_lift_sq_le k u p j
    _ = opNormE24 ^ 2 * ‖fderiv ℝ (KWMW268.T268 k u) p (Pi.single j 1)‖ ^ 2 := by rw [hfeq]
    _ ≤ opNormE24 ^ 2 *
          ((KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p) /
            (weightMin lam δ * δ ^ 2)) :=
        mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
    _ = (opNormE24 ^ 2 / (weightMin lam δ * δ ^ 2)) *
          KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p := by
        ring

/-- Proposition 3.3(3) (Written 841): translation identity for Lebesgue integrals on `cellDelta k δ m`. -/
theorem setLIntegral_cellDelta_eq (k : ℕ) (δ : ℝ) (m : Fin 3 → ℤ)
    (H : KWTargetPerturbation.Point → ℝ≥0∞) :
    ∫⁻ z in cellDelta k δ m, H (z - tau k m) ∂volume =
      ∫⁻ p in Q0boxDelta k δ, H p ∂volume := by
  rw [← lintegral_indicator (measurableSet_cellDelta k δ m),
    ← lintegral_indicator (measurableSet_Q0boxDelta k δ)]
  have hind : (cellDelta k δ m).indicator (fun z => H (z - tau k m)) =
      fun z => (Q0boxDelta k δ).indicator H (z - tau k m) := by
    funext z
    simp [Set.indicator, cellDelta]
  rw [hind, lintegral_sub_right_eq_self (fun p => (Q0boxDelta k δ).indicator H p) (tau k m)]

/-- Finiteness of the cell integral for any `tau k m`-invariant function dominated on `Q0boxDelta k δ`
by a constant multiple of `weightedDensityW rS1`. -/
theorem setLIntegral_cellDelta_lt_top_of_le_weightedDensityW (k : ℕ) (lam : ℝ)
    (u : KWMW268.MState k)
    (hI : ∫⁻ p in KWMW268.Q0box k,
      ENNReal.ofReal (KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p)
        ∂volume < ⊤)
    {δ : ℝ} (hδ : 0 < δ) (m : Fin 3 → ℤ)
    (G : KWTargetPerturbation.Point → ℝ)
    (hper : ∀ z : KWTargetPerturbation.Point, G (z - tau k m) = G z)
    {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ p ∈ Q0boxDelta k δ,
      G p ≤ C * KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p) :
    ∫⁻ z in cellDelta k δ m, ENNReal.ofReal (G z) ∂volume < ⊤ := by
  have hrew : (fun z => ENNReal.ofReal (G z)) = fun z => ENNReal.ofReal (G (z - tau k m)) := by
    funext z; rw [hper]
  have h1 : ∫⁻ z in cellDelta k δ m, ENNReal.ofReal (G z) ∂volume =
      ∫⁻ p in Q0boxDelta k δ, ENNReal.ofReal (G p) ∂volume := by
    conv_lhs => rw [hrew]
    exact setLIntegral_cellDelta_eq k δ m (fun p => ENNReal.ofReal (G p))
  have h2 : ∫⁻ p in Q0boxDelta k δ, ENNReal.ofReal (G p) ∂volume ≤
      ENNReal.ofReal C * ∫⁻ p in KWMW268.Q0box k,
        ENNReal.ofReal (KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p)
          ∂volume := by
    calc ∫⁻ p in Q0boxDelta k δ, ENNReal.ofReal (G p) ∂volume
      _ ≤ ∫⁻ p in Q0boxDelta k δ,
            ENNReal.ofReal C *
              ENNReal.ofReal
                (KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p)
              ∂volume := by
          refine setLIntegral_mono' (measurableSet_Q0boxDelta k δ) fun p hp => ?_
          rw [← ENNReal.ofReal_mul hC]
          exact ENNReal.ofReal_le_ofReal (hdom p hp)
      _ = ENNReal.ofReal C * ∫⁻ p in Q0boxDelta k δ,
            ENNReal.ofReal
              (KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p)
            ∂volume :=
          lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C * ∫⁻ p in KWMW268.Q0box k,
            ENNReal.ofReal
              (KWOneSided419.weightedDensityW KWOneSided419.rS1 lam (KWMW268.T268 k u) p)
            ∂volume :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set (Q0boxDelta_subset_Q0box k hδ)) (zero_le _)
  rw [h1]
  exact lt_of_le_of_lt h2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI)

/-- Finite-union subadditivity for set Lebesgue integrals. -/
theorem setLIntegral_biUnion_finset_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (A : ι → Set KWTargetPerturbation.Point) (F : KWTargetPerturbation.Point → ℝ≥0∞) :
    ∫⁻ z in ⋃ m ∈ s, A m, F z ∂volume ≤ ∑ m ∈ s, ∫⁻ z in A m, F z ∂volume := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le F (A a) (⋃ m ∈ s, A m)).trans (add_le_add_left ih _)

/-- Proposition 3.4 (Written 841): set Lebesgue integral over `K` is bounded by the finite sum over
translated cells whenever `K ⊆ (⋃ m ∈ s, A m) ∪ N` with `volume N = 0`. -/
theorem setLIntegral_le_sum_of_cover_union_null {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (A : ι → Set KWTargetPerturbation.Point) (N K : Set KWTargetPerturbation.Point)
    (hcov : K ⊆ (⋃ m ∈ s, A m) ∪ N) (hN : volume N = 0)
    (F : KWTargetPerturbation.Point → ℝ≥0∞) :
    ∫⁻ z in K, F z ∂volume ≤ ∑ m ∈ s, ∫⁻ z in A m, F z ∂volume := by
  calc ∫⁻ z in K, F z ∂volume
    _ ≤ ∫⁻ z in (⋃ m ∈ s, A m) ∪ N, F z ∂volume := lintegral_mono_set hcov
    _ ≤ (∫⁻ z in ⋃ m ∈ s, A m, F z ∂volume) + ∫⁻ z in N, F z ∂volume :=
        lintegral_union_le F _ N
    _ = ∫⁻ z in ⋃ m ∈ s, A m, F z ∂volume := by
        rw [setLIntegral_measure_zero N F hN, add_zero]
    _ ≤ ∑ m ∈ s, ∫⁻ z in A m, F z ∂volume := setLIntegral_biUnion_finset_le s A F

/-! ## §4. Main Theorem and Consumer Antecedents (`Written 841 §4`) -/

/-- Identity `‖v‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖v‖ ^ 2)` for any normed group element. -/
theorem enorm_rpow_two {E : Type*} [NormedAddCommGroup E] (v : E) :
    ‖v‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [← ofReal_norm_eq_enorm, ← Real.rpow_two,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg v) (by norm_num)]

/-- Conversion from `AEStronglyMeasurable` and finite `L²` set `lintegral` on `K` to `MemLp g 2 (volume.restrict K)`. -/
theorem memLp_two_of_lintegral_sq_lt_top {E : Type*} [NormedAddCommGroup E]
    {g : KWTargetPerturbation.Point → E} {K : Set KWTargetPerturbation.Point}
    (hg : AEStronglyMeasurable g (volume.restrict K))
    (hI : ∫⁻ z in K, ENNReal.ofReal (‖g z‖ ^ 2) ∂volume < ⊤) :
    MemLp g 2 (volume.restrict K) := by
  refine ⟨hg, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, enorm_rpow_two]
  exact hI

/-- On a compact set `K ⊆ ℝ⁴`, `MemLp g 2 (volume.restrict K)` implies `IntegrableOn g K volume`. -/
theorem integrableOn_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    {g : KWTargetPerturbation.Point → E} {K : Set KWTargetPerturbation.Point}
    (hK : IsCompact K) (hg : MemLp g 2 (volume.restrict K)) :
    IntegrableOn g K volume := by
  haveI : Fact (volume K < ⊤) := ⟨hK.measure_lt_top⟩
  exact memLp_one_iff_integrable.mp (hg.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))

/-- Finiteness of `∫⁻ z in K, ENNReal.ofReal (‖e24 (lift k u z)‖ ^ 2) ∂volume` for `u ∈ XlamS1 k lam`. -/
theorem lintegral_norm_e24_lift_sq_lt_top (k : ℕ) (lam : ℝ) (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.XlamS1 k lam)
    {K : Set KWTargetPerturbation.Point} (hK : IsCompact K) (hKU : K ⊆ KWMW272.Slab) :
    ∫⁻ z in K,
      ENNReal.ofReal (‖HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u z)‖ ^ 2)
        ∂volume < ⊤ := by
  obtain ⟨δ, hδ, hδ1, hδK⟩ := compact_slab_height_margin hK hKU
  obtain ⟨M, hcov⟩ := compact_subset_biUnion_cellDelta_union_seamBox k hK hδK
  have hle := setLIntegral_le_sum_of_cover_union_null (indexBox M) (cellDelta k δ)
    (seamBox k M) K hcov (volume_seamBox_zero k M)
    (fun z => ENNReal.ofReal (‖HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u z)‖ ^ 2))
  refine lt_of_le_of_lt hle (ENNReal.sum_lt_top.mpr fun m _ => ?_)
  exact setLIntegral_cellDelta_lt_top_of_le_weightedDensityW k lam u hu.2.2 hδ m
    (fun z => ‖HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u z)‖ ^ 2)
    (fun z => by dsimp only; rw [e24_lift_sub_tau])
    (div_nonneg (sq_nonneg _) (weightMin_pos lam hδ).le)
    (fun p hp => norm_e24_lift_sq_le_weightedDensityW_on_Q0boxDelta k lam u hδ hδ1 hp)

/-- Finiteness of `∫⁻ z in K, ENNReal.ofReal (‖fderiv ℝ (e24 ∘ lift k u) z (Pi.single j 1)‖ ^ 2) ∂volume`
for `u ∈ XlamS1 k lam`. -/
theorem lintegral_norm_fderiv_e24_lift_sq_lt_top (k : ℕ) (lam : ℝ) (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.XlamS1 k lam)
    {K : Set KWTargetPerturbation.Point} (hK : IsCompact K) (hKU : K ⊆ KWMW272.Slab)
    (j : Fin 4) :
    ∫⁻ z in K,
      ENNReal.ofReal
        (‖fderiv ℝ (fun w => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u w))
            z (Pi.single j 1)‖ ^ 2) ∂volume < ⊤ := by
  obtain ⟨δ, hδ, hδ1, hδK⟩ := compact_slab_height_margin hK hKU
  obtain ⟨M, hcov⟩ := compact_subset_biUnion_cellDelta_union_seamBox k hK hδK
  have hle := setLIntegral_le_sum_of_cover_union_null (indexBox M) (cellDelta k δ)
    (seamBox k M) K hcov (volume_seamBox_zero k M)
    (fun z => ENNReal.ofReal
      (‖fderiv ℝ (fun w => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u w))
          z (Pi.single j 1)‖ ^ 2))
  refine lt_of_le_of_lt hle (ENNReal.sum_lt_top.mpr fun m _ => ?_)
  exact setLIntegral_cellDelta_lt_top_of_le_weightedDensityW k lam u hu.2.2 hδ m
    (fun z => ‖fderiv ℝ (fun w => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u w))
        z (Pi.single j 1)‖ ^ 2)
    (fun z => by dsimp only; rw [fderiv_e24_lift_sub_tau])
    (div_nonneg (sq_nonneg _) (mul_pos (weightMin_pos lam hδ) (sq_pos_of_pos hδ)).le)
    (fun p hp => norm_fderiv_e24_lift_sq_le_weightedDensityW_on_Q0boxDelta k lam u hδ hδ1 hp j)

/-- Proposition 3.4 / Theorem 4.1 (strong `L²` form for partials): for `u ∈ XlamS1 k lam` and compact
`K ⊆ KWMW272.Slab`, each coordinate partial belongs to `MemLp ... 2 (volume.restrict K)`. -/
theorem memLp_two_fderiv_e24_lift (k : ℕ) (lam : ℝ) (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.XlamS1 k lam)
    (K : Set KWTargetPerturbation.Point) (hK : IsCompact K) (hKU : K ⊆ KWMW272.Slab)
    (j : Fin 4) :
    MemLp
      (fun z => fderiv ℝ (fun z => HordRouteAU4b1aSymbolTransport826.e24
        (KWMW272.lift k u z)) z (Pi.single j 1))
      2 (volume.restrict K) :=
  memLp_two_of_lintegral_sq_lt_top
    (measurable_fderiv_apply_const ℝ
      (fun z => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u z))
      (Pi.single j 1)).aestronglyMeasurable
    (lintegral_norm_fderiv_e24_lift_sq_lt_top k lam u hu hK hKU j)

/-- Theorem 4.1 (Written 841, exact `SKELETON.lean` target): compact-local `L²` membership of the
coordinate-transported periodic slab lift and compact-local `L¹` integrability of its coordinate
partials on any compact `K ⊆ KWMW272.Slab`. -/
theorem compact_local_integrability (k : ℕ) (lam : ℝ) (hlam : lam < 1)
    (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    (K : Set KWTargetPerturbation.Point) (hK : IsCompact K) (hKU : K ⊆ KWMW272.Slab) :
    MemLp (fun z => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u z))
      2 (volume.restrict K) ∧
    ∀ j : Fin 4, IntegrableOn
      (fun z => fderiv ℝ (fun z => HordRouteAU4b1aSymbolTransport826.e24
        (KWMW272.lift k u z)) z (Pi.single j 1)) K volume := by
  have _ := hlam
  have hcont : ContinuousOn
      (fun z => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u z)) K :=
    HordRouteAU4b1aSymbolTransport826.e24.continuous.comp_continuousOn
      (hu.1.1.continuousOn.mono hKU)
  have hmeas_f : AEStronglyMeasurable
      (fun z => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u z))
      (volume.restrict K) :=
    hcont.aestronglyMeasurable hK.isClosed.measurableSet
  refine ⟨memLp_two_of_lintegral_sq_lt_top hmeas_f
      (lintegral_norm_e24_lift_sq_lt_top k lam u hu.1 hK hKU), fun j => ?_⟩
  exact integrableOn_of_memLp_two hK (memLp_two_fderiv_e24_lift k lam u hu.1 K hK hKU j)

/-- Corollary 4.2 (Written 841): at the SAME `f = fun z => e24 (lift k u z)` and `U = KWMW272.Slab`,
`compact_local_integrability` discharges both the compact-local `L²` antecedent of
`ImpCutRegStatements773.InteriorRegularity4Slab24` and the slab differentiability + compact-local
`L¹` antecedents of `ImpCutRegH3FTC773.H3FTC`. -/
theorem corollary_4_2_same_f_antecedents (k : ℕ) (lam : ℝ) (hlam : lam < 1)
    (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam) :
    let f : KWTargetPerturbation.Point → HordRouteAU4b1aSymbolTransport826.E24 :=
      fun z => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u z)
    (∀ K : Set (Fin 4 → ℝ), IsCompact K → K ⊆ KWMW272.Slab →
      MemLp f 2 (volume.restrict K)) ∧
    DifferentiableOn ℝ f KWMW272.Slab ∧
    (∀ K : Set (Fin 4 → ℝ), IsCompact K → K ⊆ KWMW272.Slab →
      IntegrableOn f K volume ∧
      ∀ j : Fin 4, IntegrableOn (fun z => fderiv ℝ f z (Pi.single j 1)) K volume) := by
  refine ⟨fun K hK hKU => (compact_local_integrability k lam hlam u hu K hK hKU).1,
    HordRouteAU4b1aSymbolTransport826.e24.differentiable.comp_differentiableOn hu.1.1,
    fun K hK hKU => ?_⟩
  obtain ⟨hf2, hdf1⟩ := compact_local_integrability k lam hlam u hu K hK hKU
  exact ⟨integrableOn_of_memLp_two hK hf2, hdf1⟩

/-- Corollary 4.2 instantiated with `ImpCutRegH3FTC773.h3ftc_holds` at the same `f`. -/
theorem corollary_4_2_h3ftc_instantiated (k : ℕ) (lam : ℝ) (hlam : lam < 1)
    (u : KWMW268.MState k)
    (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    (φ : (Fin 4 → ℝ) → ℝ)
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ KWMW272.Slab) (j : Fin 4) :
    let f : (Fin 4 → ℝ) → HordRouteAU4b1aSymbolTransport826.E24 :=
      fun z => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u z)
    Integrable (fun z => fderiv ℝ φ z (Pi.single j 1) • f z) (volume.restrict KWMW272.Slab) ∧
    Integrable (fun z => φ z • fderiv ℝ f z (Pi.single j 1)) (volume.restrict KWMW272.Slab) ∧
    (∫ z, fderiv ℝ φ z (Pi.single j 1) • f z ∂(volume.restrict KWMW272.Slab)) =
      -(∫ z, φ z • fderiv ℝ f z (Pi.single j 1) ∂(volume.restrict KWMW272.Slab)) := by
  have hant := corollary_4_2_same_f_antecedents k lam hlam u hu
  exact ImpCutRegH3FTC773.h3ftc_holds HordRouteAU4b1aSymbolTransport826.E24
    KWMW272.Slab KWMW272.Slab_open
    (fun z => HordRouteAU4b1aSymbolTransport826.e24 (KWMW272.lift k u z))
    hant.2.1 hant.2.2 φ hφ hφc hφU j

/-! ## Mathematical Checks T3 & T4 (`PLAN.md` §Mathematical checks) -/

/-- T3 (1): Zero physical field `0 : MState k` lies in `KsetS1 k (PhysLm0 k) lam` for every `k, lam`. -/
theorem zero_mem_XlamS1 (k : ℕ) (lam : ℝ) :
    (0 : KWMW268.MState k) ∈ KWOneSided419.XlamS1 k lam := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : KWMW272.lift k (0 : KWMW268.MState k) = 0 := by
      funext p; simp [KWMW272.lift]
    rw [h0]
    exact differentiableOn_const 0
  · rw [map_zero]
    exact differentiableOn_const 0
  · simp [KWOneSided419.weightedDensityW, KWOneSided419.scaledJetW, map_zero]

theorem zero_mem_KsetS1 (k : ℕ) (lam : ℝ) :
    (0 : KWMW268.MState k) ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam :=
  ⟨zero_mem_XlamS1 k lam, map_zero (KWL0321.PhysLm0 k)⟩

/-- T3 (2): Nonzero smooth bump extension `ext268 0 (cutR halfSpace 1 F)` lies in `XlamS1 0 lam`
and is nonzero at `c0 ∈ Q0box 0`. -/
noncomputable def witXlamS1 : KWMW268.MState 0 :=
  KWMW268.ext268 0 (KWReal196.cutR KWTargetPerturbation.halfSpace (fun _ => (1 : ℝ)) KWMW268N.F)

theorem witXlamS1_mem (lam : ℝ) : witXlamS1 ∈ KWOneSided419.XlamS1 0 lam := by
  have hH : KWA3HolderSpace.HeightPatch (KWMW268W.Omega264 0) :=
    fun p hp => ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  refine ⟨?_, (KWOneSided419.ext_mem_XlamW_iff KWOneSided419.rS1
      (fun _ _ h => KWOneSided419.rS1_lo h) 0 lam hH KWMW268N.F KWMW268W.wit_supported).2
      (KWMW268N.wit_in_Xlam lam)⟩
  exact KWExtXlamS329.diff_lift_plain 0 KWMW268N.F
    (KWMW268N.F_contDiff.differentiable le_rfl).differentiableOn
    (fun z _ hzQ => KWMW268W.cv_zero (fun hb => hzQ (KWMW268N.ball_in_Q0 hb)))

theorem witXlamS1_ne_zero : witXlamS1 ≠ 0 := by
  intro h0
  have hval := KWMW268N.wit_Xlam_nonzero
  change KWMW268.T268 0 witXlamS1 KWMW268W.c0 ≠ 0 at hval
  rw [h0, map_zero] at hval
  exact hval rfl

/-- T4: `vOne` with all 24 coordinates equal to `1` has sup-product norm `‖vOne‖ = 1` on `State`,
whereas its Euclidean image has `‖e24 vOne‖ ^ 2 = 24`, proving `e24` is not an isometry. -/
noncomputable def vOne : KWA1BackgroundInteraction.State :=
  (fun _ _ => 1, fun _ _ => 1)

theorem toCoord_vOne (idx : Fin 24) :
    HordR444CoordinateOperator785.toCoord vOne idx = 1 := by
  fin_cases idx <;> rfl

theorem e24_vOne_apply (idx : Fin 24) :
    HordRouteAU4b1aSymbolTransport826.e24 vOne idx = 1 := by
  change (EuclideanSpace.equiv (Fin 24) ℝ) (HordRouteAU4b1aSymbolTransport826.e24 vOne) idx = 1
  rw [HordRouteAU4b1aSymbolTransport826.e24_coord, toCoord_vOne]

theorem norm_vOne : ‖vOne‖ = 1 := by
  apply le_antisymm
  · rw [Prod.norm_def, max_le_iff]
    constructor <;>
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro c
        simp [vOne]
  · have h1 : (1 : ℝ) ≤ ‖vOne.1 0‖ := by
      have := norm_le_pi_norm (vOne.1 0) (0 : Fin 3)
      simp [vOne] at this ⊢
    have h2 : ‖vOne.1 0‖ ≤ ‖vOne.1‖ := norm_le_pi_norm vOne.1 (0 : Fin 4)
    exact (h1.trans h2).trans (le_max_left _ _)

theorem norm_e24_vOne_sq :
    ‖HordRouteAU4b1aSymbolTransport826.e24 vOne‖ ^ 2 = 24 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [e24_vOne_apply]

theorem e24_not_isometry :
    ‖HordRouteAU4b1aSymbolTransport826.e24 vOne‖ ≠ ‖vOne‖ := by
  intro heq
  have hsq : ‖HordRouteAU4b1aSymbolTransport826.e24 vOne‖ ^ 2 = ‖vOne‖ ^ 2 := by rw [heq]
  rw [norm_e24_vOne_sq, norm_vOne] at hsq
  norm_num at hsq

end HordCompactLocalIntegrability843
