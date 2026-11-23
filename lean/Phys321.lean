import Lin321
import Nonvac268
/-! Job 306: `Lm` := D268 transport of the UNSCALED physical operator
`KWA1Operator.physicalLinear KWA4NahmPhysicalConnection.standardReference` (no `r`-scaling; the
y-dependence enters through the background). Transport = 268's identity-chart realization `T268 k`
(zero outside `Q0box k`): on the submodule `DomT k` (fields whose realization is differentiable on the open
chart cube), `PhysLm k u m = Pstd (corrOf (T268 k u)) (chart k m)` if `chart k m ∈ Q0box k`, else `0`;
off `DomT k` it is the choice extension (284's `LinearMap.exists_extend` template). -/
noncomputable section
open Set Filter
open scoped Classical Topology

namespace KWL0321
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0284

/-- Inverse of `correctionValue`: a state field read as a correction. -/
noncomputable def corrOf (f : StateField) : Correction := (fun p => (f p).1, fun p => (f p).2)

theorem cv_corrOf (f : StateField) : correctionValue (corrOf f) = f := rfl

theorem halfSpace_open : IsOpen halfSpace := isOpen_lt continuous_const (continuous_apply 3)

theorem Q0box_open (k : ℕ) : IsOpen (Q0box k) := by
  have h : Q0box k = (⋂ j : Fin 3, ({p : Point | -a k < p (Fin.castSucc j)} ∩ {p | p (Fin.castSucc j) < a k})) ∩
      ({p : Point | 0 < p 3} ∩ {p | p 3 < 4}) := by
    ext p; simp only [Q0box, mem_setOf_eq, mem_inter_iff, mem_iInter]
  rw [h]
  refine IsOpen.inter (isOpen_iInter_of_finite fun j => IsOpen.inter ?_ ?_) (IsOpen.inter ?_ ?_)
  · exact isOpen_lt continuous_const (continuous_apply _)
  · exact isOpen_lt (continuous_apply _) continuous_const
  · exact isOpen_lt continuous_const (continuous_apply _)
  · exact isOpen_lt (continuous_apply _) continuous_const

/-- Named linearity domain: fields whose 268 realization is differentiable on the open chart cube. -/
noncomputable def DomT (k : ℕ) : Submodule ℝ (MState k) where
  carrier := {u | DifferentiableOn ℝ (T268 k u) (Q0box k)}
  add_mem' {u v} hu hv := by
    show DifferentiableOn ℝ (T268 k (u + v)) (Q0box k); rw [map_add]; exact hu.add hv
  zero_mem' := by
    show DifferentiableOn ℝ (T268 k 0) (Q0box k); rw [map_zero]; exact differentiableOn_const 0
  smul_mem' c {u} hu := by
    show DifferentiableOn ℝ (T268 k (c • u)) (Q0box k); rw [map_smul]; exact hu.const_smul c

/-- Pointwise transported formula (zero off the open chart cube). -/
def physT (k : ℕ) (f : StateField) (p : Point) : KWAlignedAugmentedSource.Value :=
  if p ∈ Q0box k then Pstd (corrOf f) p else 0

theorem physT_add (hL : PstdLin306) (k : ℕ) {f g : StateField} (hf : DifferentiableOn ℝ f (Q0box k))
    (hg : DifferentiableOn ℝ g (Q0box k)) (p : Point) : physT k (f + g) p = physT k f p + physT k g p := by
  unfold physT
  split_ifs with hp
  · have hn := (Q0box_open k).mem_nhds hp
    have df := (hf p hp).differentiableAt hn
    have dg := (hg p hp).differentiableAt hn
    exact Pstd_add hL (corrOf f) (corrOf g) p df.fst df.snd dg.fst dg.snd
  · simp

theorem physT_smul (hL : PstdLin306) (k : ℕ) (c : ℝ) {f : StateField} (hf : DifferentiableOn ℝ f (Q0box k)) (p : Point) :
    physT k (c • f) p = c • physT k f p := by
  unfold physT
  split_ifs with hp
  · have df := (hf p hp).differentiableAt ((Q0box_open k).mem_nhds hp)
    exact Pstd_smul hL c (corrOf f) p df.fst df.snd
  · simp

/-- The transported formula as a linear map on `DomT k`, output read at `chart k m`. -/
def physW (hL : PstdLin306) (k : ℕ) : DomT k →ₗ[ℝ] MSource k where
  toFun u m := physT k (T268 k (u : MState k)) (chart k m)
  map_add' u v := by
    funext m
    simp only [Submodule.coe_add, Pi.add_apply, map_add]
    exact physT_add hL k u.2 v.2 _
  map_smul' c u := by
    funext m
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, map_smul]
    exact physT_smul hL k c u.2 _

/-- **The repaired `Lm`**: D268 transport of the unscaled physical operator at the standard reference. -/
def PhysLm (hL : PstdLin306) (k : ℕ) : MState k →ₗ[ℝ] MSource k :=
  Classical.choose (LinearMap.exists_extend (physW hL k))

theorem PhysLm_eq (hL : PstdLin306) (k : ℕ) {u : MState k} (hu : u ∈ DomT k) (m : MPt k) :
    PhysLm hL k u m = physT k (T268 k u) (chart k m) := by
  have := Classical.choose_spec (LinearMap.exists_extend (physW hL k))
  exact congrFun (congrArg (fun F => F ⟨u, hu⟩) this) m

/-- First test object: `PhysLm k` fills the `Lm` binder of `D268`. -/
def D268Phys (hL : PstdLin306) (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) : KWMW248.ModelMaps (MState k) (MSource k) :=
  D268 k (PhysLm hL k) Gm

/-- On the chart cube, the realization of the extension of cut domain data is the data. -/
theorem T_ext_cut (k : ℕ) (w : Correction) {q : Point} (hq : q ∈ Q0box k) :
    T268 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w))) q =
      correctionValue w q := by
  have hh : q ∈ halfSpace := hq.2.1
  have hc := KWMW268N.chart_proj k hq
  simp only [T268, TV, ext268, extV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hq, LinearMap.comp_apply,
    LinearMap.funLeft_apply, hc, KWReal196.cutR, if_pos hh, one_smul]

theorem T_ext_ev (k : ℕ) (w : Correction) {q : Point} (hq : q ∈ Q0box k) :
    T268 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w))) =ᶠ[𝓝 q]
      correctionValue w :=
  Filter.eventuallyEq_of_mem ((Q0box_open k).mem_nhds hq) fun _ h => T_ext_cut k w h

theorem cv_diff {w : Correction} (hw : SmoothCorrection w) {q : Point} (hq : q ∈ halfSpace) :
    DifferentiableAt ℝ (correctionValue w) q :=
  (hw.contDiffAt (halfSpace_open.mem_nhds hq)).differentiableAt (by simp)

/-- Domain inclusion (proved, no restriction): ext268-images of smooth corrections lie in `DomT k`. -/
theorem ext_mem_DomT (k : ℕ) {w : Correction} (hw : SmoothCorrection w) :
    ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) ∈ DomT k := fun q hq =>
  ((cv_diff hw hq.2.1).congr_of_eventuallyEq (T_ext_ev k w hq)).differentiableWithinAt

/-- Locality of the physical operator. -/
theorem Pstd_local (v w : Correction) (p : Point) (h : correctionValue v =ᶠ[𝓝 p] correctionValue w)
    (hw : DifferentiableAt ℝ (correctionValue w) p) : Pstd v p = Pstd w p := by
  have h1 : v.1 =ᶠ[𝓝 p] w.1 := h.mono fun q hq => congrArg Prod.fst hq
  have h2 : v.2 =ᶠ[𝓝 p] w.2 := h.mono fun q hq => congrArg Prod.snd hq
  have hw1 : DifferentiableAt ℝ w.1 p := hw.fst
  have hw2 : DifferentiableAt ℝ w.2 p := hw.snd
  have hv1 := hw1.congr_of_eventuallyEq h1
  have hv2 := hw2.congr_of_eventuallyEq h2
  have hd1 : KWStaticKWReconstruction.derivatives v.1 p = KWStaticKWReconstruction.derivatives w.1 p := by
    funext axis
    rw [← KWA1PullbackJets.fderiv_coordinate v.1 p hv1, ← KWA1PullbackJets.fderiv_coordinate w.1 p hw1,
      h1.fderiv_eq]
  have hd2 : KWStaticKWReconstruction.derivatives v.2 p = KWStaticKWReconstruction.derivatives w.2 p := by
    funext axis
    rw [← KWA1PullbackJets.fderiv_coordinate v.2 p hv2, ← KWA1PullbackJets.fderiv_coordinate w.2 p hw2,
      h2.fderiv_eq]
  simp only [Pstd, KWA1Operator.physicalLinear, hd1, hd2, h1.eq_of_nhds, h2.eq_of_nhds]

theorem Pstd_zero (hL : PstdLin306) (p : Point) : Pstd 0 p = 0 := by
  have := Pstd_smul hL 0 0 p (by show DifferentiableAt ℝ (fun _ => 0) p; exact differentiableAt_const _)
    (by show DifferentiableAt ℝ (fun _ => 0) p; exact differentiableAt_const _)
  simpa using this

/-- Named domain restriction on the consumer's `Ω` (one Prop): each `Ω n` is closed and its half-space part
lies in the open chart cube. Holds at the 264 (c) datum (heights `[1/4,1/2]`, tangential ball `1 < a k`). -/
def InCore306 (k : ℕ) (Ω : ℕ → Set Point) (N : ℕ) : Prop :=
  ∀ n < N, IsClosed (Ω n) ∧ Ω n ∩ halfSpace ⊆ Q0box k

/-- **SeamProp268 at the repaired `Lm`** (every `Gm`, `λ`), under the named restriction `InCore306`. -/
theorem seam_PhysLm (hL : PstdLin306) (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ)
    (hC : InCore306 k Ω N) : SeamProp268 k (PhysLm hL k) Gm lam Ω N := by
  intro n hn w hw
  obtain ⟨hcl, hsub⟩ := hC n hn
  have hmem := ext_mem_DomT k hw.1
  funext m
  show extS268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (Pstd w)) m =
    PhysLm hL k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w))) m
  rw [PhysLm_eq hL k hmem]
  have hE : ∀ q ∈ Q0box k, T268 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w))) =ᶠ[𝓝 q]
      correctionValue w := fun q hq => T_ext_ev k w hq
  simp only [KWReal196.cutR, LinearMap.coe_mk, AddHom.coe_mk, one_smul] at hE
  simp only [extS268, extV, LinearMap.comp_apply, LinearMap.funLeft_apply, KWReal196.cutR, LinearMap.coe_mk,
    AddHom.coe_mk, one_smul, physT]
  by_cases hq : chart k m ∈ Q0box k
  · have hh : chart k m ∈ halfSpace := hq.2.1
    simp only [if_pos hh, if_pos hq]
    exact (Pstd_local _ _ _ (hE _ hq) (cv_diff hw.1 hh)).symm
  · simp only [if_neg hq]
    by_cases hh : chart k m ∈ halfSpace
    · simp only [if_pos hh]
      have hnot : chart k m ∉ Ω n := fun h => hq (hsub ⟨h, hh⟩)
      have hev : correctionValue w =ᶠ[𝓝 (chart k m)] correctionValue (0 : Correction) := by
        filter_upwards [hcl.isOpen_compl.mem_nhds hnot, halfSpace_open.mem_nhds hh] with q h1 h2
        rw [hw.2.1 q h2 h1]; rfl
      have hz0 : DifferentiableAt ℝ (correctionValue (0 : Correction)) (chart k m) := by
        show DifferentiableAt ℝ (fun _ => (0 : KWA1BackgroundInteraction.State)) _
        exact differentiableAt_const _
      rw [Pstd_local w 0 _ hev hz0]
      exact Pstd_zero hL _
    · simp [hh]

end KWL0321
