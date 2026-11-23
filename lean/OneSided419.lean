import Plain329
/-! Job 419: ORDINARY-MW-CARRIERS-ONESIDED-Lean (406 [H-ONESIDED] repair).
(b) Weight-generic copies of the 268 `Xlam`/`HmuG` and 272 `XlamS`/`HmuS` (`r` replaces `rS`, nothing
else changes; at `r = rS` they are the accepted definitions by `rfl`). The one-sided weight `rS1` equals
`y` on `y ≤ 1` and is `≥ 1` on `y ≥ 1` (`= 1` on `y ≥ 2`); primed carriers are the `rS1` instances.
(c) Consumer read `HmuGW r → WeightedHolderOn` on a height patch inside the chart cube, for EVERY weight
with `r y = y` on `(0,1]` (it never reads the ceiling); `BPropS1` from BProp268 clause 1 and the plain box
binder; `SeamProp268` and `ExtSeam268` read no carrier weight. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology

namespace KWOneSided419
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272

/-! ## (b) weight-generic carriers -/

noncomputable def scaledJetW (r : ℝ → ℝ) (f : Point → KWA1BackgroundInteraction.State) (p : Point) : ℝ :=
  ‖f p‖ ^ 2 + ∑ axis : Fin 4, ‖r (p 3) • fderiv ℝ f p (Pi.single axis 1)‖ ^ 2

noncomputable def weightedDensityW (r : ℝ → ℝ) (lam : ℝ) (f : Point → KWA1BackgroundInteraction.State)
    (p : Point) : ℝ :=
  r (p 3) ^ (-2 * lam - 1) * scaledJetW r f p

noncomputable def XlamW (r : ℝ → ℝ) (k : ℕ) (lam : ℝ) : Set (MState k) := {u |
  DifferentiableOn ℝ (T268 k u) (Q0box k) ∧
    ∫⁻ p in Q0box k, ENNReal.ofReal (weightedDensityW r lam (T268 k u) p) < ⊤}

noncomputable def C0BoundW {E : Type*} [NormedAddCommGroup E] (r : ℝ → ℝ) (k : ℕ) (gamma C : ℝ)
    (f : Point → E) : Prop :=
  (∀ p ∈ Q0box k, ‖f p‖ ≤ C) ∧
  (∀ p ∈ Q0box k, ∀ q ∈ Q0box k, dist p q ≤ r (p 3) / 2 → ‖f p - f q‖ ≤ C * (dist p q / r (p 3)) ^ gamma)

noncomputable def HmuGW (r : ℝ → ℝ) (k : ℕ) (gamma mu : ℝ) : Set (MState k) := {v |
  let F : Point → KWA1BackgroundInteraction.State := fun p => (r (p 3)) ^ (-mu) • T268 k v p
  DifferentiableOn ℝ F (Q0box k) ∧ ∃ C : ℝ, 0 ≤ C ∧ C0BoundW r k gamma C F ∧
    ∀ i : Fin 4, C0BoundW r k gamma C (fun p => r (p 3) • fderiv ℝ F p (Pi.single i 1))}

/-- 272 seam clause kept verbatim; only the weight inside the 268 clause is generic. -/
noncomputable def XlamSW (r : ℝ → ℝ) (k : ℕ) (lam : ℝ) : Set (MState k) :=
  {u | DifferentiableOn ℝ (lift k u) Slab ∧ u ∈ XlamW r k lam}

noncomputable def HmuSW (r : ℝ → ℝ) (k : ℕ) (mu : ℝ) : Set (MState k) :=
  {v | DifferentiableOn ℝ (lift k v) Slab ∧ v ∈ HmuGW r k (1/3) mu}

/-- At `r = rS` the generic carriers ARE the accepted 268/272 carriers. -/
theorem XlamW_rS (k : ℕ) (lam : ℝ) : XlamW rS k lam = Xlam k lam := rfl
theorem HmuGW_rS (k : ℕ) (gamma mu : ℝ) : HmuGW rS k gamma mu = HmuG k gamma mu := rfl
theorem XlamSW_rS (k : ℕ) (lam : ℝ) : XlamSW rS k lam = XlamS k lam := rfl
theorem HmuSW_rS (k : ℕ) (mu : ℝ) : HmuSW rS k mu = HmuS k mu := rfl

/-! ## the one-sided weight -/

/-- `rS1 = y` on `y ≤ 1`, `= 1` on `y ≥ 2`, smooth (same `smoothTransition` gluing as `rS`). -/
noncomputable def rS1 (y : ℝ) : ℝ :=
  (1 - Real.smoothTransition (y - 1)) * y + Real.smoothTransition (y - 1) * 1

theorem rS1_lo {y : ℝ} (hy : y ≤ 1) : rS1 y = y := by
  simp [rS1, Real.smoothTransition.zero_of_nonpos (by linarith : y - 1 ≤ 0)]

theorem rS1_hi {y : ℝ} (hy : 2 ≤ y) : rS1 y = 1 := by
  simp [rS1, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ y - 1)]

theorem rS1_ge_one {y : ℝ} (hy : 1 ≤ y) : 1 ≤ rS1 y := by
  have s0 := Real.smoothTransition.nonneg (y - 1)
  have s1 := Real.smoothTransition.le_one (y - 1)
  unfold rS1
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - Real.smoothTransition (y - 1)) (by linarith : (0:ℝ) ≤ y - 1)]

theorem rS1_pos {y : ℝ} (h0 : 0 < y) : 0 < rS1 y := by
  rcases le_or_lt y 1 with h | h
  · rw [rS1_lo h]; exact h0
  · linarith [rS1_ge_one h.le]

theorem rS1_le4 {y : ℝ} (_h0 : 0 ≤ y) (h4 : y ≤ 4) : rS1 y ≤ 4 := by
  have s0 := Real.smoothTransition.nonneg (y - 1)
  have s1 := Real.smoothTransition.le_one (y - 1)
  unfold rS1
  nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0:ℝ) ≤ 1 - Real.smoothTransition (y - 1))]

theorem rS1_contDiff {n : ℕ∞} : ContDiff ℝ n rS1 := by
  unfold rS1
  have hs : ContDiff ℝ n (fun y : ℝ => Real.smoothTransition (y - 1)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact ((contDiff_const.sub hs).mul contDiff_id).add (hs.mul contDiff_const)

/-- On the height patch `(0,1]` both weights are `y`. -/
theorem rS1_patch {y : ℝ} (h1 : y ≤ 1) : rS1 y = y := rS1_lo h1
theorem rS_patch {y : ℝ} (h1 : y ≤ 1) : rS y = y := rS_lo (by linarith)

/-! ## primed carriers (406 [H-ONESIDED]) -/

noncomputable def XlamS1 (k : ℕ) (lam : ℝ) : Set (MState k) := XlamSW rS1 k lam
noncomputable def HmuS1 (k : ℕ) (mu : ℝ) : Set (MState k) := HmuSW rS1 k mu
noncomputable def KsetS1 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) : Set (MState k) :=
  {u | u ∈ XlamS1 k lam ∧ Lm u = 0}
noncomputable def MWHypS1 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (lam : ℝ) : Prop :=
  KWMW248.MWHyp (D268 k Lm Gm) lam (XlamS1 k lam) (KsetS1 k Lm lam) (HmuS1 k)
noncomputable def BPropS1 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) : Prop :=
  KWMW248.BProp (D268 k Lm Gm) lam Ω N (XlamS1 k lam) (HmuS1 k)

/-! ## (c) consumer read: never reads the ceiling -/

/-- `HmuGW r → WeightedHolderOn` on any height patch inside the chart cube, for every weight equal to `y`
on `(0,1]`. -/
theorem hmuW_weightedHolder (r : ℝ → ℝ) (hr : ∀ y : ℝ, 0 < y → y ≤ 1 → r y = y) {k : ℕ} {mu : ℝ}
    {Ω : Set Point} (hΩ : KWA3HolderSpace.HeightPatch Ω) (hbox : Ω ⊆ Q0box k) {v : MState k}
    (hv : v ∈ HmuGW r k (1/3) mu) : KWA3HolderSpace.WeightedHolderOn Ω mu (1/3) (T268 k v) := by
  simp only [HmuGW, Set.mem_setOf_eq] at hv
  obtain ⟨_, C, hC, ⟨h1, h2⟩, _⟩ := hv
  refine ⟨C, hC, fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · have e := hr _ (hΩ p hp).1 (hΩ p hp).2
    have := h1 p (hbox hp)
    dsimp only at this
    rw [e] at this
    exact this
  · have e := hr _ (hΩ p hp).1 (hΩ p hp).2
    have e' := hr _ (hΩ q hq).1 (hΩ q hq).2
    have := h2 p (hbox hp) q (hbox hq) (by rw [e]; exact hpq)
    dsimp only at this
    rw [e, e'] at this
    exact this

theorem hmuS1_weightedHolder {k : ℕ} {mu : ℝ} {Ω : Set Point} (hΩ : KWA3HolderSpace.HeightPatch Ω)
    (hbox : Ω ⊆ Q0box k) {v : MState k} (hv : v ∈ HmuS1 k mu) :
    KWA3HolderSpace.WeightedHolderOn Ω mu (1/3) (T268 k v) :=
  hmuW_weightedHolder rS1 (fun _ _ h => rS1_lo h) hΩ hbox hv.2

/-- The same read on the accepted two-sided `Hmu` (so BProp268 clause 2 never read the ceiling either). -/
theorem hmu_weightedHolder {k : ℕ} {mu : ℝ} {Ω : Set Point} (hΩ : KWA3HolderSpace.HeightPatch Ω)
    (hbox : Ω ⊆ Q0box k) {v : MState k} (hv : v ∈ Hmu k mu) :
    KWA3HolderSpace.WeightedHolderOn Ω mu (1/3) (T268 k v) :=
  hmuW_weightedHolder rS (fun _ _ h => rS_lo (by linarith)) hΩ hbox hv

/-! ## (c) clause 1: the extension of domain data sees only `y ≤ 1` -/

/-- Pointwise: on the chart cube, the realized extension of domain data supported in a height patch has
the same weighted density for EVERY two weights that agree on `(0,1]`. -/
theorem density_eq (r r' : ℝ → ℝ) (hrr : ∀ y : ℝ, 0 < y → y ≤ 1 → r y = r' y) (k : ℕ) (lam : ℝ)
    {Om : Set Point} (hH : KWA3HolderSpace.HeightPatch Om) (F : StateField)
    (hF : SupportedInHalfSpace Om F) {p : Point} (hp : p ∈ Q0box k) :
    weightedDensityW r lam (T268 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) F))) p =
      weightedDensityW r' lam (T268 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) F))) p := by
  set f := T268 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) F)) with hf
  rcases le_or_lt (p 3) 1 with h | h
  · simp only [weightedDensityW, scaledJetW, hrr _ hp.2.1 h]
  · -- above the patch the realized field vanishes on an open neighbourhood
    have hU : IsOpen (Q0box k ∩ {q : Point | 1 < q 3}) :=
      (KWMW268Seam.Q0box_open k).inter (isOpen_lt continuous_const (continuous_apply 3))
    have hzero : ∀ q ∈ Q0box k ∩ {q : Point | 1 < q 3}, f q = 0 := by
      intro q hq
      rw [hf, KWMW268C.realize_local k _ q hq.1]
      have hqh : q ∈ halfSpace := hq.1.2.1
      rw [KWReal196.cutR_apply halfSpace _ _ _ hqh, one_smul]
      exact hF q hqh (fun hqO => by have := (hH q hqO).2; have := hq.2; simp only [Set.mem_setOf_eq] at this; linarith)
    have hev : f =ᶠ[𝓝 p] fun _ => 0 :=
      Filter.eventually_of_mem (hU.mem_nhds ⟨hp, h⟩) hzero
    have h0 : f p = 0 := hzero p ⟨hp, h⟩
    have hd : fderiv ℝ f p = 0 := by rw [hev.fderiv_eq]; simp
    simp only [weightedDensityW, scaledJetW, h0, hd, norm_zero, ContinuousLinearMap.zero_apply, smul_zero]
    simp

/-- Clause-1 transfer: for domain data on a height patch the 268 `Xlam` and the generic `XlamW r` agree
on the extension, for every weight `r` equal to `y` on `(0,1]`. -/
theorem ext_mem_XlamW_iff (r : ℝ → ℝ) (hr : ∀ y : ℝ, 0 < y → y ≤ 1 → r y = y) (k : ℕ) (lam : ℝ)
    {Om : Set Point} (hH : KWA3HolderSpace.HeightPatch Om) (F : StateField)
    (hF : SupportedInHalfSpace Om F) :
    ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) F) ∈ XlamW r k lam ↔
      ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) F) ∈ Xlam k lam := by
  rw [← XlamW_rS]
  have hI : ∫⁻ p in Q0box k, ENNReal.ofReal
        (weightedDensityW r lam (T268 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) F))) p) =
      ∫⁻ p in Q0box k, ENNReal.ofReal
        (weightedDensityW rS lam (T268 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) F))) p) := by
    refine setLIntegral_congr_fun (KWMW268Seam.Q0box_open k).measurableSet (Filter.Eventually.of_forall fun p hp => ?_)
    rw [density_eq r rS (fun y h0 h1 => by rw [hr y h0 h1, rS_lo (by linarith)]) k lam hH F hF hp]
  simp only [XlamW, Set.mem_setOf_eq, hI]

/-- Clause 1 of 248's `BProp` on the primed carriers: BProp268 clause 1, the box binder and the height
patch (`KWFinal233.P1`) give membership in `XlamS1` (seam part from accepted 329 `extSeam_of_box`). -/
theorem ext_mem_XlamS1 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (hb : BProp268 k Lm Gm lam Ω N) (hbox : ∀ n < N, Ω n ⊆ Q0box k)
    (hH : ∀ n, KWA3HolderSpace.HeightPatch (Ω n)) :
    ∀ n < N, ∀ w : Correction, OrdinaryDomainData (Ω n) lam w →
      (D268 k Lm Gm).ext (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) ∈ XlamS1 k lam :=
  fun n hn w hw => ⟨KWExtXlamS329.extSeam_of_box k Lm Gm lam Ω N hbox n hn w hw,
    (ext_mem_XlamW_iff rS1 (fun _ _ h => rS1_lo h) k lam (hH n) _ hw.2.1).2 (hb.1 n hn w hw)⟩

/-- PRIMARY (c): 248's `BProp` on the one-sided carriers from `BProp268` (only its clause 1 is read: see
`bpropS1_of_clause1`), the plain box binder, nesting and the height patch. Clause 2 is proved outright. -/
theorem bpropS1_of (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (hb : BProp268 k Lm Gm lam Ω N) (hbox : ∀ n < N, Ω n ⊆ Q0box k)
    (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n) (hH : ∀ n, KWA3HolderSpace.HeightPatch (Ω n)) :
    BPropS1 k Lm Gm lam Ω N :=
  ⟨ext_mem_XlamS1 k Lm Gm lam Ω N hb hbox hH,
   fun n hn _ _ _ _ hx => hmuS1_weightedHolder (hH (n + 1)) ((hP2 n).trans (hbox n hn)) hx⟩

/-- Same, taking only BProp268 clause 1 (the clause-2 hypothesis is not needed). -/
theorem bpropS1_of_clause1 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ)
    (hb1 : ∀ n < N, ∀ w : Correction, OrdinaryDomainData (Ω n) lam w →
      (D268 k Lm Gm).ext (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) ∈ Xlam k lam)
    (hbox : ∀ n < N, Ω n ⊆ Q0box k) (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n) (hH : ∀ n, KWA3HolderSpace.HeightPatch (Ω n)) :
    BPropS1 k Lm Gm lam Ω N :=
  ⟨fun n hn w hw => ⟨KWExtXlamS329.extSeam_of_box k Lm Gm lam Ω N hbox n hn w hw,
    (ext_mem_XlamW_iff rS1 (fun _ _ h => rS1_lo h) k lam (hH n) _ hw.2.1).2 (hb1 n hn w hw)⟩,
   fun n hn _ _ _ _ hx => hmuS1_weightedHolder (hH (n + 1)) ((hP2 n).trans (hbox n hn)) hx⟩

/-- Converse on clause 1: the primed clause 1 gives back BProp268 clause 1 (no information lost). -/
theorem bprop268_clause1_of_S1 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ) (h : BPropS1 k Lm Gm lam Ω N)
    (hH : ∀ n, KWA3HolderSpace.HeightPatch (Ω n)) :
    ∀ n < N, ∀ w : Correction, OrdinaryDomainData (Ω n) lam w →
      (D268 k Lm Gm).ext (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) ∈ Xlam k lam :=
  fun n hn w hw => (ext_mem_XlamW_iff rS1 (fun _ _ h => rS1_lo h) k lam (hH n) _ hw.2.1).1 (h.1 n hn w hw).2

/-- BProp268 clause 2 is itself a theorem under the box binder (it never read the ceiling). -/
theorem bprop268_clause2_of_box (k : ℕ) (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ)
    (hbox : ∀ n < N, Ω n ⊆ Q0box k) (hP2 : ∀ n, Ω (n + 1) ⊆ Ω n)
    (hH : ∀ n, KWA3HolderSpace.HeightPatch (Ω n)) :
    ∀ n < N, ∀ mu : ℝ, lam < mu → mu < 1 → ∀ x ∈ Hmu k mu,
      KWA3HolderSpace.WeightedHolderOn (Ω (n + 1)) mu (1/3) (T268 k x) :=
  fun n hn _ _ _ _ hx => hmu_weightedHolder (hH (n + 1)) ((hP2 n).trans (hbox n hn)) hx

/-! ## (c) SeamProp268 and ExtSeam268 read no carrier -/

/-- `SeamProp268` mentions only the maps `D268`: it is the same Prop on the primed carriers. -/
theorem seamProp_primed (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) : SeamProp268 k Lm Gm lam Ω N = KWMW248.SeamProp (D268 k Lm Gm) lam Ω N := rfl

/-- `ExtSeam268` is the seam clause shared by `XlamS` and `XlamS1`; discharged by the box binder (329). -/
theorem extSeam_primed (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (hbox : ∀ n < N, Ω n ⊆ Q0box k) :
    ∀ n < N, ∀ w : Correction, OrdinaryDomainData (Ω n) lam w →
      DifferentiableOn ℝ (lift k ((D268 k Lm Gm).ext
        (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)))) Slab :=
  KWExtXlamS329.extSeam_of_box k Lm Gm lam Ω N hbox

end KWOneSided419
