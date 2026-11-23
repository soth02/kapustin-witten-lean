import Bind538
import Index371
set_option autoImplicit false
noncomputable section
set_option pp.fullNames true
#check KWMW268N.chart_proj
#check KWMW272.rS_le4
#check KWFmu387.mkQ'
namespace KWGraph545
open KWTargetPerturbation KWMW268 KWMW272

abbrev X540 (k : ℕ) (mu : ℝ) := KWHmu396.HmuQ k mu
abbrev Fraw540 (k : ℕ) (mu : ℝ) := KWFmu387.FmuQ k KWFmu370.St (1/3) mu

/-- Periodicity is asserted only on the open slab; no face value is constrained. -/
noncomputable def PeriodicInterior (k : ℕ) (f : Point → KWFmu370.St) : Prop :=
  ∀ p ∈ Slab, ∀ i : Fin 3,
    f (fun j => p j + (Pi.single (Fin.castSucc i) (2 * a k) : Point) j) = f p

/-- Existence, not a choice of representative. This is the S1 periodic source condition. -/
noncomputable def HasPeriodicRep (k : ℕ) (mu : ℝ) (q : Fraw540 k mu) : Prop :=
  ∃ f : Point → KWFmu370.St, ContinuousOn f Slab ∧ PeriodicInterior k f ∧
    Set.EqOn f (KWFmu387.TVq k KWFmu370.St (1/3) mu q) (Q0box k)

noncomputable def FperSub540 (k : ℕ) (mu : ℝ) : Submodule ℝ (Fraw540 k mu) where
  carrier := HasPeriodicRep k mu
  zero_mem' := by
    refine ⟨0, continuousOn_const, ?_, ?_⟩
    · intro p hp i; rfl
    · intro p hp; simp
  add_mem' := by
    rintro q r ⟨f, hf, hfp, hfq⟩ ⟨g, hg, hgp, hgr⟩
    refine ⟨f + g, hf.add hg, ?_, ?_⟩
    · intro p hp i
      change f _ + g _ = f p + g p
      rw [hfp p hp i, hgp p hp i]
    · intro p hp
      simp only [map_add, Pi.add_apply, hfq hp, hgr hp]
  smul_mem' := by
    rintro c q ⟨f, hf, hfp, hfq⟩
    refine ⟨c • f, hf.const_smul c, ?_, ?_⟩
    · intro p hp i
      change c • f _ = c • f p
      rw [hfp p hp i]
    · intro p hp
      simp only [map_smul, Pi.smul_apply, hfq hp]

abbrev Fper540 (k : ℕ) (mu : ℝ) := FperSub540 k mu

noncomputable def iF540 (k : ℕ) (mu : ℝ) : Fper540 k mu →L[ℝ] Fraw540 k mu :=
  (FperSub540 k mu).subtypeL

theorem fper_mem_iff (k : ℕ) (mu : ℝ) (q : Fraw540 k mu) :
    q ∈ FperSub540 k mu ↔ HasPeriodicRep k mu q := Iff.rfl

/-- The factorization consumes the actual output-representative proof, not Fraw=Fper. -/
noncomputable def factorPeriodic {k : ℕ} {mu : ℝ}
    (Lraw : X540 k mu →L[ℝ] Fraw540 k mu)
    (hper : ∀ u, HasPeriodicRep k mu (Lraw u)) : X540 k mu →L[ℝ] Fper540 k mu :=
  Lraw.codRestrict (FperSub540 k mu) hper

theorem factorPeriodic_commutes {k : ℕ} {mu : ℝ}
    (Lraw : X540 k mu →L[ℝ] Fraw540 k mu)
    (hper : ∀ u, HasPeriodicRep k mu (Lraw u)) :
    (iF540 k mu).comp (factorPeriodic Lraw hper) = Lraw := rfl

theorem factorPeriodic_unique {k : ℕ} {mu : ℝ}
    (Lraw : X540 k mu →L[ℝ] Fraw540 k mu)
    (hper : ∀ u, HasPeriodicRep k mu (Lraw u))
    (T : X540 k mu →L[ℝ] Fper540 k mu)
    (hT : (iF540 k mu).comp T = Lraw) : T = factorPeriodic Lraw hper := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  exact DFunLike.congr_fun hT u

/-- N1 compact exhaustion, with the required tangential margin. -/
noncomputable def exhaustionBox (k j : ℕ) : Set Point :=
  {p | (∀ i : Fin 3, -(a k + 1) ≤ p (Fin.castSucc i) ∧
      p (Fin.castSucc i) ≤ a k + 1) ∧
    1 / ((j : ℝ) + 1) ≤ p 3 ∧ p 3 ≤ 4 - 1 / ((j : ℝ) + 1)}

noncomputable def euclideanDist (p q : Point) : ℝ :=
  Real.sqrt (∑ i : Fin 4, (p i - q i)^2)

noncomputable def normalizedForcing (mu : ℝ) (f : Point → KWFmu370.St) :
    Point → KWFmu370.St := fun p => rS (p 3) ^ (1-mu) • f p

noncomputable def firstPartial (f : Point → KWFmu370.St) (i : Fin 4) :
    Point → KWFmu370.St := fun p => fderiv ℝ f p (Pi.single i 1)

noncomputable def boxSup (k j : ℕ) (f : Point → KWFmu370.St) : ℝ :=
  sSup {v | ∃ p ∈ exhaustionBox k j, v = ‖f p‖}

noncomputable def boxHolder (k j : ℕ) (f : Point → KWFmu370.St) : ℝ :=
  sSup {v | ∃ p ∈ exhaustionBox k j, ∃ q ∈ exhaustionBox k j, p ≠ q ∧
    v = ‖f p - f q‖ / euclideanDist p q ^ (1/4 : ℝ)}

noncomputable def forcingSeminorm (k j : ℕ) (mu : ℝ) (f : Point → KWFmu370.St) : ℝ :=
  boxSup k j (normalizedForcing mu f) +
    ∑ i : Fin 4, (boxSup k j (firstPartial (normalizedForcing mu f) i) +
      boxHolder k j (firstPartial (normalizedForcing mu f) i))

/-- Explicit local C^(1,1/4) clauses, independent of the exhaustion growth condition. -/
noncomputable def LocalForcingRegular (k : ℕ) (mu : ℝ) (f : Point → KWFmu370.St) : Prop :=
  ContDiffOn ℝ 1 (normalizedForcing mu f) Slab ∧
    ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, 0 ≤ C ∧
      (∀ p ∈ exhaustionBox k j, ‖normalizedForcing mu f p‖ ≤ C) ∧
      (∀ i : Fin 4, ∀ p ∈ exhaustionBox k j,
        ‖firstPartial (normalizedForcing mu f) i p‖ ≤ C) ∧
      (∀ i : Fin 4, ∀ p ∈ exhaustionBox k j, ∀ q ∈ exhaustionBox k j,
        ‖firstPartial (normalizedForcing mu f) i p -
          firstPartial (normalizedForcing mu f) i q‖ ≤
          C * euclideanDist p q ^ (1/4 : ℝ))

/-- N1 membership retains boundedness BEFORE a real supremum could define its norm. -/
noncomputable def ZMembership540 (k : ℕ) (mu : ℝ) (q : Fper540 k mu) : Prop :=
  ∃ f : Point → KWFmu370.St, ContinuousOn f Slab ∧ PeriodicInterior k f ∧
    Set.EqOn f (KWFmu387.TVq k KWFmu370.St (1/3) mu q.1) (Q0box k) ∧
    LocalForcingRegular k mu f ∧
    BddAbove {v : ℝ | ∃ j : ℕ, 1 ≤ j ∧ v = (2 : ℝ)^(-(j : ℤ)) * forcingSeminorm k j mu f}

/-- Carrier only. No inherited F-norm is installed in place of the N1 norm. -/
noncomputable def Z540 (k : ℕ) (mu : ℝ) : Type := {q : Fper540 k mu // ZMembership540 k mu q}

noncomputable def iZCarrier540 (k : ℕ) (mu : ℝ) (z : Z540 k mu) : Fper540 k mu := z.1

noncomputable def ECarrier540 {k : ℕ} {mu : ℝ} (L : X540 k mu →L[ℝ] Fper540 k mu) : Type :=
  {xz : X540 k mu × Z540 k mu // L xz.1 = iZCarrier540 k mu xz.2}

theorem eCarrier_mem {k : ℕ} {mu : ℝ} (L : X540 k mu →L[ℝ] Fper540 k mu)
    (u : X540 k mu) (z : Z540 k mu) :
    (∃ e : ECarrier540 L, e.1 = (u,z)) ↔ L u = iZCarrier540 k mu z := by
  constructor
  · rintro ⟨e, he⟩
    simpa only [he] using e.2
  · intro h
    exact ⟨⟨(u,z),h⟩,rfl⟩

section Graph
variable {k : ℕ} {mu : ℝ}
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable (L : X540 k mu →L[ℝ] Fper540 k mu) (iZ : Z →L[ℝ] Fper540 k mu)

/-- Graph infrastructure only: Z and its norm remain explicit parameters until N1 is built. -/
noncomputable def graphSub : Submodule ℝ (X540 k mu × Z) :=
  LinearMap.ker (L.comp (ContinuousLinearMap.fst ℝ (X540 k mu) Z) -
    iZ.comp (ContinuousLinearMap.snd ℝ (X540 k mu) Z)).toLinearMap

abbrev Graph := graphSub L iZ

noncomputable def graphInput : Graph L iZ →L[ℝ] X540 k mu :=
  (ContinuousLinearMap.fst ℝ (X540 k mu) Z).comp (graphSub L iZ).subtypeL

noncomputable def graphOutput : Graph L iZ →L[ℝ] Z :=
  (ContinuousLinearMap.snd ℝ (X540 k mu) Z).comp (graphSub L iZ).subtypeL

theorem mem_graph_iff (xz : X540 k mu × Z) :
    xz ∈ graphSub L iZ ↔ L xz.1 = iZ xz.2 := by
  change L xz.1 - iZ xz.2 = 0 ↔ _
  exact sub_eq_zero

theorem graph_closed : IsClosed (graphSub L iZ : Set (X540 k mu × Z)) :=
  ContinuousLinearMap.isClosed_ker (L.comp (ContinuousLinearMap.fst ℝ (X540 k mu) Z) -
    iZ.comp (ContinuousLinearMap.snd ℝ (X540 k mu) Z))

theorem graph_commutes : iZ.comp (graphOutput L iZ) = L.comp (graphInput L iZ) := by
  apply ContinuousLinearMap.ext
  intro e
  exact ((mem_graph_iff L iZ e.1).1 e.2).symm

theorem graphInput_injective (hiZ : Function.Injective iZ) :
    Function.Injective (graphInput L iZ) := by
  intro e f h
  apply Subtype.ext
  apply Prod.ext h
  apply hiZ
  have he := (mem_graph_iff L iZ e.1).1 e.2
  have hf := (mem_graph_iff L iZ f.1).1 f.2
  exact he.symm.trans ((congrArg L h).trans hf)

theorem graph_range : LinearMap.range (graphOutput L iZ) =
    (LinearMap.range L).comap iZ.toLinearMap := by
  ext z
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.1.1, (mem_graph_iff L iZ e.1).1 e.2⟩
  · rintro ⟨u, hu⟩
    exact ⟨⟨(u,z), (mem_graph_iff L iZ (u,z)).2 hu⟩, rfl⟩

theorem graph_range_closed (hFred : KWFred371.IsFredholmAtPin L) :
    IsClosed (LinearMap.range (graphOutput L iZ) : Set Z) := by
  rw [graph_range]
  exact hFred.range_closed.preimage iZ.continuous

noncomputable def kernelEquiv :
    LinearMap.ker (graphOutput L iZ) ≃ₗ[ℝ] LinearMap.ker L where
  toFun e := ⟨e.1.1.1, by
    have h := (mem_graph_iff L iZ e.1.1).1 e.1.2
    have hz : e.1.1.2 = 0 := e.2
    change L e.1.1.1 = 0
    rw [hz, map_zero] at h
    exact h⟩
  invFun u := ⟨⟨(u.1,0), (mem_graph_iff L iZ (u.1,0)).2 (by
    simpa only [map_zero] using u.2)⟩, rfl⟩
  left_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    change (e.1.1.1, (0 : Z)) = e.1.1
    apply Prod.ext
    · rfl
    · exact e.2.symm
  right_inv u := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def cokerMap :
    (Z ⧸ LinearMap.range (graphOutput L iZ)) →ₗ[ℝ]
      (Fper540 k mu ⧸ LinearMap.range L) :=
  (LinearMap.range (graphOutput L iZ)).mapQ
    (LinearMap.range L) iZ.toLinearMap (by rw [graph_range])

theorem cokerMap_injective : Function.Injective (cokerMap L iZ) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro q hq
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective
    (LinearMap.range (graphOutput L iZ)) q
  apply (Submodule.Quotient.mk_eq_zero _).2
  rw [graph_range]
  change iZ z ∈ LinearMap.range L
  exact (Submodule.Quotient.mk_eq_zero _).1 hq

/-- N3 transfer for an explicit normed forcing space and continuous inclusion.
This does not construct the N1 forcing space. -/
theorem graph_fredholm (hFred : KWFred371.IsFredholmAtPin L) :
    KWFred371.IsFredholmAtPin (graphOutput L iZ) where
  ker_fd := by
    letI := hFred.ker_fd
    exact Module.Finite.of_injective (kernelEquiv L iZ).toLinearMap (kernelEquiv L iZ).injective
  range_closed := graph_range_closed L iZ hFred
  coker_fd := by
    letI := hFred.coker_fd
    exact Module.Finite.of_injective (cokerMap L iZ) (cokerMap_injective L iZ)

theorem graph_index (hFred : KWFred371.IsFredholmAtPin L) :
    KWFred371.fredIndex L ≤ KWFred371.fredIndex (graphOutput L iZ) := by
  letI := hFred.coker_fd
  have hk := (kernelEquiv L iZ).finrank_eq
  have hc := LinearMap.finrank_le_finrank_of_injective (cokerMap_injective L iZ)
  unfold KWFred371.fredIndex
  rw [hk]
  exact sub_le_sub_left (Int.ofNat_le.mpr hc) _

/-- The inherited maximum graph norm is equivalent to the N2 sum norm. -/
theorem graph_norm_equiv (e : Graph L iZ) :
    ‖e‖ ≤ ‖graphInput L iZ e‖ + ‖graphOutput L iZ e‖ ∧
      ‖graphInput L iZ e‖ + ‖graphOutput L iZ e‖ ≤ 2 * ‖e‖ := by
  change max ‖e.1.1‖ ‖e.1.2‖ ≤ ‖e.1.1‖ + ‖e.1.2‖ ∧
    ‖e.1.1‖ + ‖e.1.2‖ ≤ 2 * max ‖e.1.1‖ ‖e.1.2‖
  constructor
  · exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  · nlinarith [le_max_left ‖e.1.1‖ ‖e.1.2‖, le_max_right ‖e.1.1‖ ‖e.1.2‖]

theorem cokerMap_surjective_iff : Function.Surjective (cokerMap L iZ) ↔
    ∀ f : Fper540 k mu, ∃ z : Z, ∃ u : X540 k mu, f = iZ z + L u := by
  constructor
  · intro h f
    obtain ⟨q, hq⟩ := h (Submodule.Quotient.mk f)
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective
      (LinearMap.range (graphOutput L iZ)) q
    have hm : iZ z - f ∈ LinearMap.range L := (Submodule.Quotient.eq _).1 hq
    obtain ⟨u, hu⟩ := hm
    refine ⟨z, -u, ?_⟩
    rw [map_neg, hu]
    abel
  · intro h q
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range L) q
    obtain ⟨z, u, hfu⟩ := h f
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    change Submodule.Quotient.mk (iZ z) = Submodule.Quotient.mk f
    apply (Submodule.Quotient.eq _).2
    refine ⟨-u, ?_⟩
    rw [map_neg, hfu]
    abel

theorem graph_index_eq_iff (hFred : KWFred371.IsFredholmAtPin L) :
    KWFred371.fredIndex (graphOutput L iZ) = KWFred371.fredIndex L ↔
      ∀ f : Fper540 k mu, ∃ z : Z, ∃ u : X540 k mu, f = iZ z + L u := by
  letI := hFred.coker_fd
  letI := (graph_fredholm L iZ hFred).coker_fd
  have hk := (kernelEquiv L iZ).finrank_eq
  rw [← cokerMap_surjective_iff L iZ]
  constructor
  · intro h
    have hc : Module.finrank ℝ (Z ⧸ LinearMap.range (graphOutput L iZ)) =
        Module.finrank ℝ (Fper540 k mu ⧸ LinearMap.range L) := by
      unfold KWFred371.fredIndex at h
      rw [hk] at h
      omega
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hc).mp
      (cokerMap_injective L iZ)
  · intro h
    have hc := (LinearEquiv.ofBijective (cokerMap L iZ) ⟨cokerMap_injective L iZ, h⟩).finrank_eq
    unfold KWFred371.fredIndex
    rw [hk, hc]

theorem kernelEquiv_norm (e : LinearMap.ker (graphOutput L iZ)) :
    ‖kernelEquiv L iZ e‖ = ‖e‖ := by
  change ‖e.1.1.1‖ = max ‖e.1.1.1‖ ‖e.1.1.2‖
  have hz : e.1.1.2 = 0 := e.2
  rw [hz, norm_zero, max_eq_left (norm_nonneg _)]

theorem graph_complete [CompleteSpace Z] : CompleteSpace (Graph L iZ) :=
  (graph_closed L iZ).completeSpace_coe

end Graph
noncomputable def explicitState : KWFmu370.St :=
  (fun i j => if i = 0 ∧ j = 0 then 1 else 0, 0)

theorem explicitState_ne_zero : explicitState ≠ 0 := by
  intro h
  have hv := congrArg (fun v : KWFmu370.St => v.1 0 0) h
  norm_num [explicitState] at hv

noncomputable def centerPoint : Point := fun i => if i = 3 then 2 else 0

theorem center_in_chart (k : ℕ) : centerPoint ∈ Q0box k := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have hi : Fin.castSucc i ≠ (3 : Fin 4) := by
      intro h; have h' := congrArg Fin.val h; simp at h'; omega
    simp only [centerPoint, if_neg hi]
    exact ⟨neg_neg_of_pos (a_pos k), a_pos k⟩
  · norm_num [centerPoint]
  · norm_num [centerPoint]

theorem constant_weighted_chart (k : ℕ) (p : Point) (hp : p ∈ Q0box k) :
    KWFmu370.wt k 1 (fun _ : MPt k => explicitState) p = explicitState := by
  simp only [KWFmu370.wt, sub_self, neg_zero, Real.rpow_zero, one_smul,
    TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp]

noncomputable def constantRawSub (k : ℕ) : KWFmu370.FmuSub k KWFmu370.St (1/3) 1 :=
  ⟨fun _ => explicitState, by
    refine ⟨‖explicitState‖, norm_nonneg _, ?_, ?_⟩
    · intro p hp
      rw [constant_weighted_chart k p hp]
    · intro p hp q hq hpq
      rw [constant_weighted_chart k p hp, constant_weighted_chart k q hq, sub_self, norm_zero]
      exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg
        (div_nonneg dist_nonneg (rS_pos hp.2.1 hp.2.2).le) _)⟩

noncomputable def constantRaw (k : ℕ) : Fraw540 k 1 :=
  KWFmu387.mkQ' k KWFmu370.St (1/3) 1 (constantRawSub k)

theorem constantRaw_chart (k : ℕ) (p : Point) (hp : p ∈ Q0box k) :
    KWFmu387.TVq k KWFmu370.St (1/3) 1 (constantRaw k) p = explicitState := by
  change TV k KWFmu370.St (fun _ => explicitState) p = explicitState
  simp only [TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp]

theorem constantRaw_periodic (k : ℕ) : HasPeriodicRep k 1 (constantRaw k) := by
  refine ⟨fun _ => explicitState, continuousOn_const, ?_, ?_⟩
  · intro p hp i; rfl
  · intro p hp; exact (constantRaw_chart k p hp).symm

noncomputable def constantPeriodic (k : ℕ) : Fper540 k 1 :=
  ⟨constantRaw k, constantRaw_periodic k⟩

theorem constantRaw_ne_zero (k : ℕ) : constantRaw k ≠ 0 := by
  intro h
  have hv := constantRaw_chart k centerPoint (center_in_chart k)
  rw [h, map_zero] at hv
  exact explicitState_ne_zero hv.symm

theorem constantPeriodic_ne_zero (k : ℕ) : constantPeriodic k ≠ 0 := by
  intro h
  exact constantRaw_ne_zero k (congrArg Subtype.val h)

/-- A concrete nonzero Fper element, supplementary to the planned compact-support C3. -/
theorem C3_periodic_nonzero : ∃ q : Fper540 0 1, q ≠ 0 :=
  ⟨constantPeriodic 0, constantPeriodic_ne_zero 0⟩

theorem center_in_exhaustion (k j : ℕ) : centerPoint ∈ exhaustionBox k j := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hd : 0 < (j : ℝ) + 1 := by linarith
  have he : 1 / ((j : ℝ) + 1) ≤ 2 := (div_le_iff₀ hd).2 (by linarith)
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have hi : Fin.castSucc i ≠ (3 : Fin 4) := by
      intro h; have h' := congrArg Fin.val h; simp at h'; omega
    simp only [centerPoint, if_neg hi]
    have ha := a_pos k
    constructor <;> linarith
  · simpa only [centerPoint, if_pos rfl] using he
  · change 2 ≤ 4 - 1 / ((j : ℝ) + 1)
    linarith

theorem boxSup_const (k j : ℕ) (v : KWFmu370.St) :
    boxSup k j (fun _ => v) = ‖v‖ := by
  have hs : {t : ℝ | ∃ p ∈ exhaustionBox k j, t = ‖v‖} = {‖v‖} := by
    ext t
    constructor
    · rintro ⟨p, hp, ht⟩; exact ht
    · intro ht
      exact ⟨centerPoint, center_in_exhaustion k j, ht⟩
  unfold boxSup
  rw [hs, csSup_singleton]

theorem sSup_of_subset_zero (S : Set ℝ) (hS : S ⊆ {0}) : sSup S = 0 := by
  rcases Set.eq_empty_or_nonempty S with h | h
  · rw [h, Real.sSup_empty]
  · have he : S = {0} := by
      apply Set.Subset.antisymm hS
      intro x hx
      obtain ⟨y, hy⟩ := h
      have hy0 : y = 0 := hS hy
      have hx0 : x = 0 := hx
      simpa only [hx0, hy0] using hy
    rw [he, csSup_singleton]

theorem boxHolder_zero (k j : ℕ) : boxHolder k j (0 : Point → KWFmu370.St) = 0 := by
  apply sSup_of_subset_zero
  rintro t ⟨p, hp, q, hq, hpq, ht⟩
  simpa only [Pi.zero_apply, sub_self, norm_zero, zero_div] using ht

theorem firstPartial_const (v : KWFmu370.St) (i : Fin 4) :
    firstPartial (fun _ : Point => v) i = 0 := by
  funext p
  simp [firstPartial]

theorem normalized_const_one (v : KWFmu370.St) :
    normalizedForcing 1 (fun _ : Point => v) = fun _ => v := by
  funext p
  simp only [normalizedForcing, sub_self, Real.rpow_zero, one_smul]

theorem forcingSeminorm_const (k j : ℕ) (v : KWFmu370.St) :
    forcingSeminorm k j 1 (fun _ => v) = ‖v‖ := by
  have hz : boxSup k j (0 : Point → KWFmu370.St) = 0 := by
    simpa only [norm_zero] using boxSup_const k j (0 : KWFmu370.St)
  simp only [forcingSeminorm, normalized_const_one, firstPartial_const,
    boxHolder_zero, hz, boxSup_const, add_zero, zero_add, Finset.sum_const_zero]

theorem constant_local_regular (k : ℕ) : LocalForcingRegular k 1 (fun _ => explicitState) := by
  unfold LocalForcingRegular
  rw [normalized_const_one]
  refine ⟨contDiffOn_const, fun j hj => ⟨‖explicitState‖, norm_nonneg _, ?_, ?_, ?_⟩⟩
  · intro p hp; rfl
  · intro i p hp
    rw [firstPartial_const]
    simpa only [Pi.zero_apply, norm_zero] using norm_nonneg explicitState
  · intro i p hp q hq
    rw [firstPartial_const]
    simp only [Pi.zero_apply, sub_self, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

theorem constant_Z_membership (k : ℕ) : ZMembership540 k 1 (constantPeriodic k) := by
  refine ⟨fun _ => explicitState, continuousOn_const, ?_, ?_, constant_local_regular k, ?_⟩
  · intro p hp i; rfl
  · intro p hp
    exact (constantRaw_chart k p hp).symm
  · refine ⟨‖explicitState‖, ?_⟩
    rintro t ⟨j, hj, rfl⟩
    rw [forcingSeminorm_const]
    exact (mul_le_mul_of_nonneg_right
      (zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(j : ℤ) ≤ 0))
      (norm_nonneg _)).trans_eq (one_mul _)

noncomputable def constantZ (k : ℕ) : Z540 k 1 :=
  ⟨constantPeriodic k, constant_Z_membership k⟩

theorem C3_Z_nonzero : iZCarrier540 0 1 (constantZ 0) ≠ 0 := constantPeriodic_ne_zero 0

noncomputable def sawField (k : ℕ) : MPt k → KWFmu370.St :=
  fun m => chart k m 0 • explicitState

theorem saw_chart (k : ℕ) (p : Point) (hp : p ∈ Q0box k) :
    TV k KWFmu370.St (sawField k) p = p 0 • explicitState := by
  simp only [TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp, sawField,
    KWMW268N.chart_proj k hp]

theorem saw_weighted_chart (k : ℕ) (p : Point) (hp : p ∈ Q0box k) :
    KWFmu370.wt k 1 (sawField k) p = p 0 • explicitState := by
  simp only [KWFmu370.wt, sub_self, neg_zero, Real.rpow_zero, one_smul, saw_chart k p hp]

noncomputable def sawRawSub (k : ℕ) : KWFmu370.FmuSub k KWFmu370.St (1/3) 1 :=
  ⟨sawField k, by
    have hn : 0 ≤ ‖explicitState‖ := norm_nonneg _
    have ha : 0 < a k := a_pos k
    refine ⟨(a k + 4) * ‖explicitState‖, mul_nonneg (by linarith) hn, ?_, ?_⟩
    · intro p hp
      rw [saw_weighted_chart k p hp, norm_smul, Real.norm_eq_abs]
      have hb : |p 0| ≤ a k := (abs_le).2 ⟨(hp.1 0).1.le, (hp.1 0).2.le⟩
      exact mul_le_mul_of_nonneg_right (by linarith) hn
    · intro p hp q hq hpq
      rw [saw_weighted_chart k p hp, saw_weighted_chart k q hq, ← sub_smul,
        norm_smul, Real.norm_eq_abs]
      have hr : 0 < rS (p 3) := rS_pos hp.2.1 hp.2.2
      have hr4 : rS (p 3) ≤ 4 := rS_le4 hp.2.1.le hp.2.2.le
      have hx0 : 0 ≤ dist p q / rS (p 3) := div_nonneg dist_nonneg hr.le
      have hx1 : dist p q / rS (p 3) ≤ 1 := (div_le_one hr).2 (by linarith)
      have hxpow : dist p q / rS (p 3) ≤ (dist p q / rS (p 3)) ^ (1/3 : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hx0 hx1
          (by norm_num : (0 : ℝ) ≤ 1/3) (by norm_num : (1/3 : ℝ) ≤ 1)
      have hd : |p 0 - q 0| ≤ dist p q := by simpa only [Real.dist_eq] using dist_le_pi_dist p q 0
      have hdist : dist p q = rS (p 3) * (dist p q / rS (p 3)) := by field_simp
      have hp0 : 0 ≤ (dist p q / rS (p 3)) ^ (1/3 : ℝ) := Real.rpow_nonneg hx0 _
      have h1 : dist p q ≤ 4 * (dist p q / rS (p 3)) ^ (1/3 : ℝ) := by
        calc
          dist p q = rS (p 3) * (dist p q / rS (p 3)) := hdist
          _ ≤ 4 * (dist p q / rS (p 3)) := mul_le_mul_of_nonneg_right hr4 hx0
          _ ≤ 4 * (dist p q / rS (p 3)) ^ (1/3 : ℝ) := mul_le_mul_of_nonneg_left hxpow (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right (hd.trans h1) hn
      nlinarith [mul_nonneg (mul_nonneg ha.le hn) hp0]⟩

noncomputable def sawRaw (k : ℕ) : Fraw540 k 1 :=
  KWFmu387.mkQ' k KWFmu370.St (1/3) 1 (sawRawSub k)

theorem sawRaw_chart (k : ℕ) (p : Point) (hp : p ∈ Q0box k) :
    KWFmu387.TVq k KWFmu370.St (1/3) 1 (sawRaw k) p = p 0 • explicitState :=
  saw_chart k p hp

noncomputable def traceLine (t : ℝ) : Point := fun i => if i = 0 then t else centerPoint i

theorem traceLine_continuous : Continuous traceLine := by
  apply continuous_pi
  intro i
  by_cases hi : i = 0
  · simpa only [traceLine, hi, if_pos rfl] using (continuous_id : Continuous (fun t : ℝ => t))
  · simpa only [traceLine, if_neg hi] using (continuous_const : Continuous (fun _ : ℝ => centerPoint i))

theorem traceLine_slab (t : ℝ) : traceLine t ∈ Slab := by
  norm_num [traceLine, centerPoint, Slab, show (3 : Fin 4) ≠ 0 by decide]

theorem traceLine_chart (k : ℕ) (t : ℝ) (ht : t ∈ Set.Ioo (-a k) (a k)) :
    traceLine t ∈ Q0box k := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [traceLine, centerPoint] using ht
    · simpa [traceLine, centerPoint] using And.intro (neg_neg_of_pos (a_pos k)) (a_pos k)
    · simpa [traceLine, centerPoint] using And.intro (neg_neg_of_pos (a_pos k)) (a_pos k)
  · norm_num [traceLine, centerPoint, show (3 : Fin 4) ≠ 0 by decide]
  · norm_num [traceLine, centerPoint, show (3 : Fin 4) ≠ 0 by decide]

/-- Conclusion-level nonmembership: the chart sawtooth has incompatible limiting traces. -/
theorem sawRaw_not_periodic (k : ℕ) : ¬ HasPeriodicRep k 1 (sawRaw k) := by
  rintro ⟨f, hf, hper, he⟩
  have hc : Continuous (fun t => f (traceLine t)) := by
    apply continuous_iff_continuousAt.2
    intro t
    exact (hf.continuousAt (Slab_open.mem_nhds (traceLine_slab t))).comp
      traceLine_continuous.continuousAt
  have heq : Set.EqOn (fun t => f (traceLine t)) (fun t => t • explicitState)
      (Set.Ioo (-a k) (a k)) := by
    intro t ht
    change f (traceLine t) = t • explicitState
    rw [he (traceLine_chart k t ht), sawRaw_chart k _ (traceLine_chart k t ht)]
    simp [traceLine]
  have hcl := heq.closure hc (continuous_id.smul continuous_const)
  have ha : -a k < a k := by have := a_pos k; linarith
  rw [closure_Ioo (ne_of_lt ha)] at hcl
  have hlo := hcl (show -a k ∈ Set.Icc (-a k) (a k) from ⟨le_rfl, ha.le⟩)
  have hhi := hcl (show a k ∈ Set.Icc (-a k) (a k) from ⟨ha.le, le_rfl⟩)
  dsimp only at hlo hhi
  have hp := hper (traceLine (-a k)) (traceLine_slab _) 0
  have hshift : (fun j => traceLine (-a k) j +
      (Pi.single (Fin.castSucc (0 : Fin 3)) (2 * a k) : Point) j) = traceLine (a k) := by
    funext j
    fin_cases j <;> simp [traceLine, centerPoint, Pi.single_apply] <;> ring
  rw [hshift, hlo, hhi] at hp
  have hval := congrArg (fun v : KWFmu370.St => v.1 0 0) hp
  have ha0 := a_pos k
  simp [explicitState] at hval
  linarith

theorem C4_Fper_proper : ∃ q : Fraw540 0 1, q ∉ FperSub540 0 1 :=
  ⟨sawRaw 0, sawRaw_not_periodic 0⟩


/-- Conclusion-level drop of the injectivity hypothesis on iZ. -/
theorem C2_drop_injective :
    ¬ Function.Injective (graphInput
      (0 : X540 0 1 →L[ℝ] Fper540 0 1) (0 : ℝ →L[ℝ] Fper540 0 1)) := by
  intro h
  let e : Graph (0 : X540 0 1 →L[ℝ] Fper540 0 1) (0 : ℝ →L[ℝ] Fper540 0 1) :=
    ⟨(0,1), (mem_graph_iff _ _ _).2 rfl⟩
  have he : e = 0 := h rfl
  have hz := congrArg (fun x : Graph (0 : X540 0 1 →L[ℝ] Fper540 0 1)
    (0 : ℝ →L[ℝ] Fper540 0 1) => x.1.2) he
  norm_num [e] at hz

/-- Conclusion-level failure of graph membership when the actual graph equation is omitted. -/
theorem C2_drop_graph_equation :
    ¬ ∃ e : ECarrier540 (0 : X540 0 1 →L[ℝ] Fper540 0 1),
      e.1 = (0, constantZ 0) := by
  rw [eCarrier_mem]
  intro h
  exact C3_Z_nonzero h.symm

end KWGraph545
