import KerRealGluedRepresentativeAE1068
import KerRealSmoothRepresentativeGlue1066Consumer
set_option autoImplicit false
noncomputable section
namespace KerRealGluedRepresentativeAE1068Consumer
open KWA3StaticSlices MeasureTheory Set
  KerRealSmoothPatchOverlap1063Consumer
  KerRealSmoothRepresentativeGlue1066Consumer
open scoped ContDiff Classical

/-- Arbitrary-argument importer retaining every binder of `STATEMENT-SKELETON.txt`. -/
theorem glued_representative_ae_import
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (hloc : ∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
      x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ U →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z)) :
    ∃ gs : SpatialPoint → ℝ,
      (∀ z ∉ Omega, gs z = 0) ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
      (∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs z = g z) :=
  KerRealGluedRepresentativeAE1068.glued_representative_ae Omega hOmega g hg hloc

/-- Weakened-statement companion with `hOmega : IsOpen Omega` dropped (`derivable(built)` from `hloc`
via `KerRealSmoothRepresentativeGlue1066Consumer.isOpen_of_hloc1066`). -/
theorem glued_representative_ae_of_hloc1068
    (Omega : Set SpatialPoint)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (hloc : ∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
      x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ U →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z)) :
    ∃ gs : SpatialPoint → ℝ,
      (∀ z ∉ Omega, gs z = 0) ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
      (∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs z = g z) :=
  KerRealGluedRepresentativeAE1068.glued_representative_ae
    Omega (isOpen_of_hloc1066 Omega g hloc) g hg hloc

/-- Converse direction of `OBS-KERREAL-1045-R1GLOBAL-HLOC-EQUIVALENT-NOT-WEAKER`: any global smooth
representative `gs` on open `Omega` with compact-test pairings on `Omega` already witnesses `hloc`
via the single patch `(Omega, gs)`. -/
theorem hloc_of_global_smooth_representative1068
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g gs : SpatialPoint → ℝ)
    (hgs_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega)
    (hgs_pair : ∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
      HasCompactSupport phi → tsupport phi ⊆ Omega →
      (∫ z : SpatialPoint, gs z * phi z) = ∫ z : SpatialPoint, g z * phi z) :
    ∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
      x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ U →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z) :=
  fun x hx => ⟨Omega, gs, hx, hOmega, Subset.rfl, hgs_smooth, hgs_pair⟩

/-- Explicit same-representative transfer: for any fixed candidate `gs : SpatialPoint → ℝ`
satisfying P06's valid-patch agreement `Set.EqOn gs h U`, that very same `gs` satisfies
`∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs z = g z`. -/
theorem glued_representative_same_gs_ae1068
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g gs : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (hloc : ∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
      x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ U →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z))
    (hgs_eqOn : ∀ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
      IsOpen U → U ⊆ Omega → ContDiffOn ℝ (∞ : WithTop ℕ∞) h U →
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ U →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z) →
      Set.EqOn gs h U) :
    ∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs z = g z := by
  classical
  have hpatch_ae : ∀ (W : Set SpatialPoint) (h : SpatialPoint → ℝ),
      IsOpen W → W ⊆ Omega → ContDiffOn ℝ (∞ : WithTop ℕ∞) h W →
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ W →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z) →
      (∀ᵐ z : SpatialPoint ∂volume, z ∈ W → gs z = g z) := by
    intro W h hW_open hW_sub hh hpair
    have hloc_ae : ∀ᵐ z : SpatialPoint ∂volume, z ∈ W → h z = g z :=
      KerRealLocalPairingAE1054.local_ae_of_compact_test_pairings
        W hW_open g h (hg.mono_set hW_sub) hh hpair
    have heq_W : Set.EqOn gs h W := hgs_eqOn W h hW_open hW_sub hh hpair
    filter_upwards [hloc_ae] with z hz hzW
    exact (heq_W hzW).trans (hz hzW)
  have hloc_sub : ∀ i : Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
      (i : SpatialPoint) ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ U →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z) :=
    fun i => hloc (i : SpatialPoint) i.2
  choose U h hxU hU_open hU_sub hh hpair using hloc_sub
  exact (KerRealCountablePatchAE1066.countable_cover_ae_transfer
    Omega hOmega g gs U hU_open hxU hU_sub
    (fun i => hpatch_ae (U i) (h i) (hU_open i) (hU_sub i) (hh i) (hpair i))).2

/-- Joint existential packaging both the P06 valid-patch `Set.EqOn` property and the P07 global
almost-everywhere equality for the same witness `gs`. -/
theorem glued_representative_ae_with_patch_eqOn1068
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (hloc : ∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
      x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ U →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z)) :
    ∃ gs : SpatialPoint → ℝ,
      (∀ z ∉ Omega, gs z = 0) ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
      (∀ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
        IsOpen U → U ⊆ Omega → ContDiffOn ℝ (∞ : WithTop ℕ∞) h U →
        (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
          HasCompactSupport phi → tsupport phi ⊆ U →
          (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z) →
        Set.EqOn gs h U) ∧
      (∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs z = g z) := by
  rcases KerRealSmoothRepresentativeGlue1066.smooth_representative_glue
      Omega hOmega g hg hloc with ⟨gs, hgs_ext, hgs_smooth, hgs_eqOn⟩
  exact ⟨gs, hgs_ext, hgs_smooth, hgs_eqOn,
    glued_representative_same_gs_ae1068 Omega hOmega g gs hg hloc hgs_eqOn⟩

/-- Open-set rigidity: any `gs` that is `C^∞` on open `Omega` and equals `g` `volume`-a.e. on `Omega`
agrees pointwise everywhere on `Omega` with any continuous `k` that also equals `g` `volume`-a.e. on `Omega`. -/
theorem eqOn_of_smooth_and_ae_eq_g1068
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g gs k : SpatialPoint → ℝ)
    (hgs_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega)
    (hk_cont : ContinuousOn k Omega)
    (hgs_ae : ∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs z = g z)
    (hk_ae : ∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → k z = g z) :
    Set.EqOn gs k Omega := by
  have hae_imp : ∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs z = k z := by
    filter_upwards [hgs_ae, hk_ae] with z hgs hk hz
    exact (hgs hz).trans (hk hz).symm
  have hae_res : gs =ᵐ[volume.restrict Omega] k :=
    (ae_restrict_iff' hOmega.measurableSet).mpr hae_imp
  exact Measure.eqOn_open_of_ae_eq hae_res hOmega hgs_smooth.continuousOn hk_cont

/-- Uniqueness of the global witness: any two total functions `gs1, gs2` satisfying the three
conclusion clauses of `glued_representative_ae` on `(Omega, hOmega, g)` are equal everywhere on
`SpatialPoint`, certifying that the witness `gs` is uniquely pinned to the P06 candidate. -/
theorem unique_of_glued_representative_ae1068
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g gs1 gs2 : SpatialPoint → ℝ)
    (hgs1_ext : ∀ z ∉ Omega, gs1 z = 0)
    (hgs1_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) gs1 Omega)
    (hgs1_ae : ∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs1 z = g z)
    (hgs2_ext : ∀ z ∉ Omega, gs2 z = 0)
    (hgs2_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) gs2 Omega)
    (hgs2_ae : ∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs2 z = g z) :
    gs1 = gs2 := by
  ext z
  by_cases hz : z ∈ Omega
  · exact eqOn_of_smooth_and_ae_eq_g1068 Omega hOmega g gs1 gs2
      hgs1_smooth hgs2_smooth.continuousOn hgs1_ae hgs2_ae hz
  · exact (hgs1_ext z hz).trans (hgs2_ext z hz).symm

/-! ### Constant-one fixtures on arbitrary open, empty, unbounded, half-space, and disconnected domains -/

/-- On any open `Omega`, `glued_representative_ae` applied to `g = 1` produces a smooth
representative `gs` on `Omega` taking value `1` on all of `Omega` (`Set.EqOn gs 1 Omega`),
`0` outside `Omega`, and satisfying `∀ᵐ z ∂volume, z ∈ Omega → gs z = 1`. -/
theorem glued_representative_ae_const_one1068
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega) :
    ∃ gs : SpatialPoint → ℝ,
      (∀ z ∉ Omega, gs z = 0) ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
      (∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs z = (1 : ℝ)) ∧
      Set.EqOn gs (fun _ : SpatialPoint => (1 : ℝ)) Omega := by
  rcases KerRealGluedRepresentativeAE1068.glued_representative_ae
      Omega hOmega (fun _ => 1) (locallyIntegrableOn_const 1)
      (hloc_const_one1066 Omega hOmega) with ⟨gs, hgs_ext, hgs_smooth, hgs_ae⟩
  refine ⟨gs, hgs_ext, hgs_smooth, hgs_ae, ?_⟩
  exact eqOn_of_smooth_and_ae_eq_g1068 Omega hOmega (fun _ => 1) gs (fun _ => 1)
    hgs_smooth continuousOn_const hgs_ae (Filter.Eventually.of_forall (fun _ _ => rfl))

/-- Empty domain `Omega = ∅` for arbitrary total `g : SpatialPoint → ℝ`. -/
theorem glued_representative_ae_empty1068 (g : SpatialPoint → ℝ) :
    ∃ gs : SpatialPoint → ℝ,
      (∀ z : SpatialPoint, gs z = 0) ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) gs (∅ : Set SpatialPoint) ∧
      (∀ᵐ z : SpatialPoint ∂volume, z ∈ (∅ : Set SpatialPoint) → gs z = g z) := by
  rcases KerRealGluedRepresentativeAE1068.glued_representative_ae
      ∅ isOpen_empty g (fun _ hx => False.elim hx) (fun _ hx => False.elim hx) with
    ⟨gs, hgs_ext, hgs_smooth, hgs_ae⟩
  exact ⟨gs, fun z => hgs_ext z (not_mem_empty z), hgs_smooth, hgs_ae⟩

/-- Unbounded full space `Omega = univ` with `g = 1` (locally integrable on `univ`, not globally `L¹`). -/
theorem glued_representative_ae_univ_const_one1068 :
    ∃ gs : SpatialPoint → ℝ,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) gs univ ∧
      (∀ᵐ z : SpatialPoint ∂volume, z ∈ (univ : Set SpatialPoint) → gs z = (1 : ℝ)) ∧
      (∀ z : SpatialPoint, gs z = 1) := by
  rcases glued_representative_ae_const_one1068 univ isOpen_univ with
    ⟨gs, _, hgs_smooth, hgs_ae, hgs_eqOn⟩
  exact ⟨gs, hgs_smooth, hgs_ae, fun z => hgs_eqOn (mem_univ z)⟩

/-- Unbounded open half-space `Omega = openHalfSpace1066 = {z | 0 < z 0}` with `g = 1`:
the chosen `gs` equals `1` throughout the interior (`Set.EqOn gs 1 openHalfSpace1066` and
`gs ptPos1066 = 1`), is `0` outside (`∀ z ∉ openHalfSpace1066, gs z = 0` and `gs 0 = 0`),
and exhibits a boundary jump across `z 0 = 0`. -/
theorem glued_representative_ae_halfSpace_const_one1068 :
    ∃ gs : SpatialPoint → ℝ,
      (∀ z ∉ openHalfSpace1066, gs z = 0) ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) gs openHalfSpace1066 ∧
      (∀ᵐ z : SpatialPoint ∂volume, z ∈ openHalfSpace1066 → gs z = (1 : ℝ)) ∧
      Set.EqOn gs (fun _ : SpatialPoint => (1 : ℝ)) openHalfSpace1066 ∧
      gs ptPos1066 = 1 ∧ gs 0 = 0 ∧ gs ptPos1066 ≠ gs 0 := by
  rcases glued_representative_ae_const_one1068 openHalfSpace1066 isOpen_openHalfSpace1066 with
    ⟨gs, hgs_ext, hgs_smooth, hgs_ae, hgs_eqOn⟩
  have hpos : gs ptPos1066 = 1 := hgs_eqOn ptPos_mem_openHalfSpace1066
  have h0 : gs 0 = 0 := hgs_ext 0 zero_not_mem_openHalfSpace1066
  refine ⟨gs, hgs_ext, hgs_smooth, hgs_ae, hgs_eqOn, hpos, h0, ?_⟩
  rw [hpos, h0]
  norm_num

/-- Unbounded disconnected open domain `disconnectedHalfSpaces1066 = {z | z 0 < 0} ∪ {z | 0 < z 0}`
with `g = 1`: `gs = 1` on both open half-space components and `gs 0 = 0` on the separating hyperplane. -/
theorem glued_representative_ae_disconnected1068 :
    ∃ gs : SpatialPoint → ℝ,
      (∀ z ∉ disconnectedHalfSpaces1066, gs z = 0) ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) gs disconnectedHalfSpaces1066 ∧
      (∀ᵐ z : SpatialPoint ∂volume, z ∈ disconnectedHalfSpaces1066 → gs z = (1 : ℝ)) ∧
      Set.EqOn gs (fun _ : SpatialPoint => (1 : ℝ)) disconnectedHalfSpaces1066 ∧
      gs ptNeg1066 = 1 ∧ gs ptPos1066 = 1 ∧ gs 0 = 0 := by
  rcases glued_representative_ae_const_one1068
      disconnectedHalfSpaces1066 isOpen_disconnectedHalfSpaces1066 with
    ⟨gs, hgs_ext, hgs_smooth, hgs_ae, hgs_eqOn⟩
  exact ⟨gs, hgs_ext, hgs_smooth, hgs_ae, hgs_eqOn,
    hgs_eqOn ptNeg_mem_disconnectedHalfSpaces1066,
    hgs_eqOn ptPos_mem_disconnectedHalfSpaces1066,
    hgs_ext 0 zero_not_mem_disconnectedHalfSpaces1066⟩

/-! ### Retained `singletonSpike` fixture and semantic refutations of mutated statements -/

/-- On any set `W`, `0 = singletonSpike z` holds `volume`-almost-everywhere. -/
theorem zero_ae_imp_eq_singletonSpike1068 (W : Set SpatialPoint) :
    ∀ᵐ z : SpatialPoint ∂volume, z ∈ W → (0 : ℝ) = singletonSpike z := by
  filter_upwards [ae_ne_zero1063] with z hz _
  exact (singletonSpike_of_ne_zero1063 hz).symm

/-- On `Omega = univ` with `g = singletonSpike` (raw value `1` at `0` but `0` a.e.),
`glued_representative_ae` produces `gs = 0` on `univ`, satisfying `gs =ᵐ[volume] singletonSpike`
while `gs 0 = 0 ≠ 1 = singletonSpike 0`. -/
theorem glued_representative_ae_univ_singletonSpike1068 :
    ∃ gs : SpatialPoint → ℝ,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) gs univ ∧
      (∀ᵐ z : SpatialPoint ∂volume, z ∈ (univ : Set SpatialPoint) → gs z = singletonSpike z) ∧
      Set.EqOn gs (fun _ : SpatialPoint => (0 : ℝ)) univ ∧
      gs 0 = 0 ∧ singletonSpike 0 = 1 := by
  rcases KerRealGluedRepresentativeAE1068.glued_representative_ae
      univ isOpen_univ singletonSpike locallyIntegrableOn_singletonSpike_univ1063
      hloc_singletonSpike_univ1066 with ⟨gs, _, hgs_smooth, hgs_ae⟩
  have heq0 : Set.EqOn gs (fun _ : SpatialPoint => (0 : ℝ)) univ :=
    eqOn_of_smooth_and_ae_eq_g1068 univ isOpen_univ singletonSpike gs (fun _ => 0)
      hgs_smooth continuousOn_const hgs_ae (zero_ae_imp_eq_singletonSpike1068 univ)
  exact ⟨gs, hgs_smooth, hgs_ae, heq0, heq0 (mem_univ 0), singletonSpike_zero1063⟩

/-- `0 = 1` does not hold `volume`-almost-everywhere on `univ`. -/
theorem not_ae_univ_zero_eq_one1068 :
    ¬ (∀ᵐ z : SpatialPoint ∂volume, z ∈ (univ : Set SpatialPoint) → (0 : ℝ) = (1 : ℝ)) := by
  intro hae
  have heq : Set.EqOn (fun _ : SpatialPoint => (0 : ℝ)) (fun _ : SpatialPoint => (1 : ℝ)) univ :=
    eqOn_of_smooth_and_ae_eq_g1068 univ isOpen_univ (fun _ => 1) (fun _ => 0) (fun _ => 1)
      contDiffOn_const continuousOn_const hae (Filter.Eventually.of_forall (fun _ _ => rfl))
  have h01 : (0 : ℝ) = 1 := heq (mem_univ 0)
  norm_num at h01

/-- Semantic refutation of Mutant 1 (`mutant-pointwise-raw-g-conclusion`): replacing the a.e.
conclusion `∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs z = g z` with pointwise raw equality
`∀ z : SpatialPoint, z ∈ Omega → gs z = g z` is false for every witness `gs` at `Omega = univ`,
`g = singletonSpike` (any candidate `gs` smooth on `univ` that equals `singletonSpike` everywhere
must also equal `0` everywhere by open-set rigidity, contradicting `singletonSpike 0 = 1`). -/
theorem mutant_pointwise_raw_g_conclusion_false1068 :
    ¬ (∀ (Omega : Set SpatialPoint), IsOpen Omega →
        ∀ (g : SpatialPoint → ℝ), LocallyIntegrableOn g Omega volume →
        (∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
          x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
          (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
            HasCompactSupport phi → tsupport phi ⊆ U →
            (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z)) →
        ∃ gs : SpatialPoint → ℝ,
          (∀ z ∉ Omega, gs z = 0) ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
          (∀ z : SpatialPoint, z ∈ Omega → gs z = g z)) := by
  intro hm
  rcases hm univ isOpen_univ singletonSpike locallyIntegrableOn_singletonSpike_univ1063
      hloc_singletonSpike_univ1066 with ⟨gs, _, hgs_smooth, hgs_pt⟩
  have heq0 : Set.EqOn gs (fun _ : SpatialPoint => (0 : ℝ)) univ :=
    eqOn_of_smooth_and_ae_eq_g1068 univ isOpen_univ singletonSpike gs (fun _ => 0)
      hgs_smooth continuousOn_const
      (Filter.Eventually.of_forall hgs_pt)
      (zero_ae_imp_eq_singletonSpike1068 univ)
  have h0 : gs 0 = 0 := heq0 (mem_univ 0)
  have h1 : gs 0 = 1 := (hgs_pt 0 (mem_univ 0)).trans singletonSpike_zero1063
  have h01 : (0 : ℝ) = 1 := h0.symm.trans h1
  norm_num at h01

/-- Semantic refutation of Mutant 2 (`mutant-zero-everywhere-clause`): strengthening the exterior
vanishing clause `∀ z ∉ Omega, gs z = 0` to `∀ z : SpatialPoint, gs z = 0` is false for every
witness `gs` at `Omega = univ`, `g = 1`. -/
theorem mutant_zero_everywhere_clause_false1068 :
    ¬ (∀ (Omega : Set SpatialPoint), IsOpen Omega →
        ∀ (g : SpatialPoint → ℝ), LocallyIntegrableOn g Omega volume →
        (∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
          x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
          (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
            HasCompactSupport phi → tsupport phi ⊆ U →
            (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z)) →
        ∃ gs : SpatialPoint → ℝ,
          (∀ z : SpatialPoint, gs z = 0) ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
          (∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs z = g z)) := by
  intro hm
  rcases hm univ isOpen_univ (fun _ => 1) (locallyIntegrableOn_const 1)
      (hloc_const_one1066 univ isOpen_univ) with ⟨gs, hgs0, _, hgs_ae⟩
  apply not_ae_univ_zero_eq_one1068
  filter_upwards [hgs_ae] with z hz hz_univ
  exact (hgs0 z).symm.trans (hz hz_univ)

/-- Semantic refutation of Mutant 3 (`mutant-unrestricted-ae-conclusion`): dropping the domain
guard `z ∈ Omega →` in the a.e. conclusion (claiming `∀ᵐ z : SpatialPoint ∂volume, gs z = g z`
across all of `SpatialPoint`) is false for every witness `gs` at `Omega = ∅`, `g = 1`, where
exterior vanishing forces `gs = 0` everywhere while `g = 1`. -/
theorem mutant_unrestricted_ae_conclusion_false1068 :
    ¬ (∀ (Omega : Set SpatialPoint), IsOpen Omega →
        ∀ (g : SpatialPoint → ℝ), LocallyIntegrableOn g Omega volume →
        (∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
          x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
          (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
            HasCompactSupport phi → tsupport phi ⊆ U →
            (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z)) →
        ∃ gs : SpatialPoint → ℝ,
          (∀ z ∉ Omega, gs z = 0) ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
          (∀ᵐ z : SpatialPoint ∂volume, gs z = g z)) := by
  intro hm
  rcases hm ∅ isOpen_empty (fun _ => 1) (fun _ hx => False.elim hx)
      (fun _ hx => False.elim hx) with ⟨gs, hgs_ext, _, hgs_ae⟩
  apply not_ae_univ_zero_eq_one1068
  filter_upwards [hgs_ae] with z hz _
  exact (hgs_ext z (not_mem_empty z)).symm.trans hz

/-- Semantic refutation of Mutant 4 (`mutant-same-gs-drop-patch-eqOn`): in the fixed-candidate
transfer `glued_representative_same_gs_ae1068`, dropping the P06 valid-patch agreement hypothesis
on `gs` (weakening it to `True`) is false at `Omega = univ`, `g = 1`, `gs = 0`. -/
theorem mutant_same_gs_drop_patch_eqOn_false1068 :
    ¬ (∀ (Omega : Set SpatialPoint), IsOpen Omega →
        ∀ (g gs : SpatialPoint → ℝ), LocallyIntegrableOn g Omega volume →
        (∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
          x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
          (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
            HasCompactSupport phi → tsupport phi ⊆ U →
            (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z)) →
        True →
        (∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs z = g z)) := by
  intro hm
  exact not_ae_univ_zero_eq_one1068
    (hm univ isOpen_univ (fun _ => 1) (fun _ => 0) (locallyIntegrableOn_const 1)
      (hloc_const_one1066 univ isOpen_univ) trivial)

end KerRealGluedRepresentativeAE1068Consumer
