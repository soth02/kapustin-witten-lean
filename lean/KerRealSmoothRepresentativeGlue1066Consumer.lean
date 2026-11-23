import KerRealSmoothRepresentativeGlue1066
import KerRealSmoothPatchOverlap1063Consumer
set_option autoImplicit false
noncomputable section
namespace KerRealSmoothRepresentativeGlue1066Consumer
open KWA3StaticSlices MeasureTheory Set KerRealSmoothPatchOverlap1063Consumer
open scoped ContDiff Classical

/-- Arbitrary-argument importer retaining every binder of `STATEMENT-SKELETON.txt`. -/
theorem smooth_representative_glue_import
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
        Set.EqOn gs h U) :=
  KerRealSmoothRepresentativeGlue1066.smooth_representative_glue Omega hOmega g hg hloc

/-- The local patch hypothesis `hloc` by itself implies `IsOpen Omega`, certifying why
the retained public binder `hOmega : IsOpen Omega` is redundant in the presence of `hloc`. -/
theorem isOpen_of_hloc1066
    (Omega : Set SpatialPoint) (g : SpatialPoint → ℝ)
    (hloc : ∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
      x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ U →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z)) :
    IsOpen Omega := by
  refine isOpen_iff_forall_mem_open.mpr (fun x hx => ?_)
  rcases hloc x hx with ⟨U, _, hxU, hU_open, hU_sub, _, _⟩
  exact ⟨U, hU_sub, hU_open, hxU⟩

/-- Weakened-statement companion with `hOmega : IsOpen Omega` dropped (`derivable(built)` from `hloc`
via `isOpen_of_hloc1066`). -/
theorem smooth_representative_glue_of_hloc1066
    (Omega : Set SpatialPoint)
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
        Set.EqOn gs h U) :=
  KerRealSmoothRepresentativeGlue1066.smooth_representative_glue
    Omega (isOpen_of_hloc1066 Omega g hloc) g hg hloc

/-! ### Constant-one fixtures on arbitrary open, empty, unbounded, half-space, and disconnected domains -/

/-- For any open `Omega`, `g = 1` satisfies `hloc` via the single patch `(Omega, fun _ => 1)`. -/
theorem hloc_const_one1066 (Omega : Set SpatialPoint) (hOmega : IsOpen Omega) :
    ∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
      x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ U →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, (1 : ℝ) * phi z) :=
  fun x hx => ⟨Omega, fun _ => 1, hx, hOmega, Subset.rfl, contDiffOn_const, fun _ _ _ _ => rfl⟩

/-- On any open `Omega`, `smooth_representative_glue` applied to `g = 1` produces a smooth
representative `gs` on `Omega` taking value `1` on `Omega` and `0` outside `Omega`. -/
theorem smooth_representative_glue_const_one1066
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega) :
    ∃ gs : SpatialPoint → ℝ,
      (∀ z ∉ Omega, gs z = 0) ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
      Set.EqOn gs (fun _ : SpatialPoint => (1 : ℝ)) Omega := by
  rcases KerRealSmoothRepresentativeGlue1066.smooth_representative_glue
      Omega hOmega (fun _ => 1) (locallyIntegrableOn_const 1)
      (hloc_const_one1066 Omega hOmega) with ⟨gs, hgs_ext, hgs_smooth, hgs_eqOn⟩
  exact ⟨gs, hgs_ext, hgs_smooth,
    hgs_eqOn Omega (fun _ => 1) hOmega Subset.rfl contDiffOn_const (fun _ _ _ _ => rfl)⟩

/-- Empty domain `Omega = ∅` for arbitrary total `g : SpatialPoint → ℝ`. -/
theorem smooth_representative_glue_empty1066 (g : SpatialPoint → ℝ) :
    ∃ gs : SpatialPoint → ℝ,
      (∀ z : SpatialPoint, gs z = 0) ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) gs (∅ : Set SpatialPoint) := by
  rcases KerRealSmoothRepresentativeGlue1066.smooth_representative_glue
      ∅ isOpen_empty g (fun _ hx => False.elim hx) (fun _ hx => False.elim hx) with
    ⟨gs, hgs_ext, hgs_smooth, _⟩
  exact ⟨gs, fun z => hgs_ext z (not_mem_empty z), hgs_smooth⟩

/-- Unbounded full space `Omega = univ` with `g = 1` (locally integrable on `univ`, not globally `L¹`). -/
theorem smooth_representative_glue_univ_const_one1066 :
    ∃ gs : SpatialPoint → ℝ,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) gs univ ∧
      (∀ z : SpatialPoint, gs z = 1) := by
  rcases smooth_representative_glue_const_one1066 univ isOpen_univ with
    ⟨gs, _, hgs_smooth, hgs_eqOn⟩
  exact ⟨gs, hgs_smooth, fun z => hgs_eqOn (mem_univ z)⟩

/-- The open half-space `Omega = {z | 0 < z 0}`. -/
noncomputable def openHalfSpace1066 : Set SpatialPoint := {z : SpatialPoint | 0 < z 0}

/-- `openHalfSpace1066` is open in the Pi topology on `SpatialPoint`. -/
theorem isOpen_openHalfSpace1066 : IsOpen openHalfSpace1066 :=
  isOpen_lt continuous_const (continuous_apply 0)

/-- Interior test point `(1, 1, 1)` in `openHalfSpace1066`. -/
noncomputable def ptPos1066 : SpatialPoint := fun _ => 1

/-- Exterior test point `(-1, -1, -1)` in `{z | z 0 < 0}`. -/
noncomputable def ptNeg1066 : SpatialPoint := fun _ => -1

theorem ptPos_mem_openHalfSpace1066 : ptPos1066 ∈ openHalfSpace1066 := by
  change (0 : ℝ) < 1
  norm_num

theorem zero_not_mem_openHalfSpace1066 : (0 : SpatialPoint) ∉ openHalfSpace1066 := by
  change ¬ ((0 : ℝ) < 0)
  norm_num

/-- On `Omega = {z | 0 < z 0}` with `g = 1`, `gs` equals `1` in the interior (`ptPos1066`)
and `0` outside (`0 ∈ ∂Omega`), exhibiting the permitted boundary jump across `z 0 = 0`. -/
theorem smooth_representative_glue_halfSpace_boundary_jump1066 :
    ∃ gs : SpatialPoint → ℝ,
      (∀ z ∉ openHalfSpace1066, gs z = 0) ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) gs openHalfSpace1066 ∧
      Set.EqOn gs (fun _ : SpatialPoint => (1 : ℝ)) openHalfSpace1066 ∧
      gs ptPos1066 = 1 ∧ gs 0 = 0 ∧ gs ptPos1066 ≠ gs 0 := by
  rcases smooth_representative_glue_const_one1066 openHalfSpace1066 isOpen_openHalfSpace1066 with
    ⟨gs, hgs_ext, hgs_smooth, hgs_eqOn⟩
  have hpos : gs ptPos1066 = 1 := hgs_eqOn ptPos_mem_openHalfSpace1066
  have h0 : gs 0 = 0 := hgs_ext 0 zero_not_mem_openHalfSpace1066
  refine ⟨gs, hgs_ext, hgs_smooth, hgs_eqOn, hpos, h0, ?_⟩
  rw [hpos, h0]
  norm_num

/-- Disconnected union of two open half-spaces `{z | z 0 < 0} ∪ {z | 0 < z 0}`. -/
noncomputable def disconnectedHalfSpaces1066 : Set SpatialPoint :=
  {z : SpatialPoint | z 0 < 0} ∪ {z : SpatialPoint | 0 < z 0}

theorem isOpen_disconnectedHalfSpaces1066 : IsOpen disconnectedHalfSpaces1066 :=
  (isOpen_lt (continuous_apply 0) continuous_const).union
    (isOpen_lt continuous_const (continuous_apply 0))

theorem ptNeg_mem_disconnectedHalfSpaces1066 : ptNeg1066 ∈ disconnectedHalfSpaces1066 := by
  left
  change (-1 : ℝ) < 0
  norm_num

theorem ptPos_mem_disconnectedHalfSpaces1066 : ptPos1066 ∈ disconnectedHalfSpaces1066 := by
  right
  change (0 : ℝ) < 1
  norm_num

theorem zero_not_mem_disconnectedHalfSpaces1066 :
    (0 : SpatialPoint) ∉ disconnectedHalfSpaces1066 := by
  rintro (hlt | hgt)
  · change (0 : ℝ) < 0 at hlt
    exact lt_irrefl 0 hlt
  · change (0 : ℝ) < 0 at hgt
    exact lt_irrefl 0 hgt

/-- Disconnected open domain instance: `gs = 1` on both components and `gs 0 = 0` on the
separating hyperplane `z 0 = 0`. -/
theorem smooth_representative_glue_disconnected1066 :
    ∃ gs : SpatialPoint → ℝ,
      (∀ z ∉ disconnectedHalfSpaces1066, gs z = 0) ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) gs disconnectedHalfSpaces1066 ∧
      Set.EqOn gs (fun _ : SpatialPoint => (1 : ℝ)) disconnectedHalfSpaces1066 ∧
      gs ptNeg1066 = 1 ∧ gs ptPos1066 = 1 ∧ gs 0 = 0 := by
  rcases smooth_representative_glue_const_one1066
      disconnectedHalfSpaces1066 isOpen_disconnectedHalfSpaces1066 with
    ⟨gs, hgs_ext, hgs_smooth, hgs_eqOn⟩
  exact ⟨gs, hgs_ext, hgs_smooth, hgs_eqOn,
    hgs_eqOn ptNeg_mem_disconnectedHalfSpaces1066,
    hgs_eqOn ptPos_mem_disconnectedHalfSpaces1066,
    hgs_ext 0 zero_not_mem_disconnectedHalfSpaces1066⟩

/-- A local patch representative on `openHalfSpace1066` with nonzero exterior value `2` outside `openHalfSpace1066`. -/
noncomputable def exteriorModifiedPatch1066 (z : SpatialPoint) : ℝ :=
  if z ∈ openHalfSpace1066 then 1 else 2

theorem contDiffOn_exteriorModifiedPatch1066 :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) exteriorModifiedPatch1066 openHalfSpace1066 :=
  contDiffOn_const.congr (fun _ hz => if_pos hz)

theorem integral_exteriorModifiedPatch_mul_eq_one_mul1066
    (phi : SpatialPoint → ℝ) (hsub : tsupport phi ⊆ openHalfSpace1066) :
    (∫ z : SpatialPoint, exteriorModifiedPatch1066 z * phi z) =
      ∫ z : SpatialPoint, (1 : ℝ) * phi z := by
  congr 1
  ext z
  by_cases hz : z ∈ openHalfSpace1066
  · simp [exteriorModifiedPatch1066, hz]
  · have hphi0 : phi z = 0 := by
      by_contra hne
      exact hz (hsub (subset_tsupport phi hne))
    simp [hphi0]

/-- Arbitrary exterior patch values do not affect `gs`: `gs` agrees with `exteriorModifiedPatch1066`
on `openHalfSpace1066` while `gs 0 = 0` and `exteriorModifiedPatch1066 0 = 2`. -/
theorem smooth_representative_glue_arbitrary_exterior_patch_values1066 :
    ∃ gs : SpatialPoint → ℝ,
      (∀ z ∉ openHalfSpace1066, gs z = 0) ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) gs openHalfSpace1066 ∧
      Set.EqOn gs exteriorModifiedPatch1066 openHalfSpace1066 ∧
      gs 0 = 0 ∧ exteriorModifiedPatch1066 0 = 2 := by
  rcases KerRealSmoothRepresentativeGlue1066.smooth_representative_glue
      openHalfSpace1066 isOpen_openHalfSpace1066 (fun _ => 1) (locallyIntegrableOn_const 1)
      (hloc_const_one1066 openHalfSpace1066 isOpen_openHalfSpace1066) with
    ⟨gs, hgs_ext, hgs_smooth, hgs_eqOn⟩
  refine ⟨gs, hgs_ext, hgs_smooth,
    hgs_eqOn openHalfSpace1066 exteriorModifiedPatch1066 isOpen_openHalfSpace1066 Subset.rfl
      contDiffOn_exteriorModifiedPatch1066
      (fun phi _ _ hsub => integral_exteriorModifiedPatch_mul_eq_one_mul1066 phi hsub),
    hgs_ext 0 zero_not_mem_openHalfSpace1066,
    if_neg zero_not_mem_openHalfSpace1066⟩

/-! ### Retained `singletonSpike` fixture and semantic refutations of mutated statements -/

/-- `singletonSpike` satisfies `hloc` on `univ` via the smooth zero representative `(univ, fun _ => 0)`. -/
theorem hloc_singletonSpike_univ1066 :
    ∀ x ∈ (univ : Set SpatialPoint), ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
      x ∈ U ∧ IsOpen U ∧ U ⊆ univ ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ U →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, singletonSpike z * phi z) :=
  fun x hx => ⟨univ, fun _ => 0, hx, isOpen_univ, Subset.rfl, contDiffOn_const,
    fun phi _ _ _ => integral_zero_mul_eq_singletonSpike_mul1063 phi⟩

/-- On `Omega = univ` with `g = singletonSpike`, `smooth_representative_glue` produces `gs = 0`
on `univ`, so `gs 0 = 0` while `singletonSpike 0 = 1`. -/
theorem smooth_representative_glue_univ_singletonSpike1066 :
    ∃ gs : SpatialPoint → ℝ,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) gs univ ∧
      Set.EqOn gs (fun _ : SpatialPoint => (0 : ℝ)) univ ∧
      gs 0 = 0 ∧ singletonSpike 0 = 1 := by
  rcases KerRealSmoothRepresentativeGlue1066.smooth_representative_glue
      univ isOpen_univ singletonSpike locallyIntegrableOn_singletonSpike_univ1063
      hloc_singletonSpike_univ1066 with ⟨gs, _, hgs_smooth, hgs_eqOn⟩
  have heq0 : Set.EqOn gs (fun _ : SpatialPoint => (0 : ℝ)) univ :=
    hgs_eqOn univ (fun _ => 0) isOpen_univ Subset.rfl contDiffOn_const
      (fun phi _ _ _ => integral_zero_mul_eq_singletonSpike_mul1063 phi)
  exact ⟨gs, hgs_smooth, heq0, heq0 (mem_univ 0), singletonSpike_zero1063⟩

/-- Semantic refutation of Mutant 1 (`mutant-raw-g-conclusion`): replacing the valid-patch
agreement conclusion `Set.EqOn gs h U` with `Set.EqOn gs g U` (requiring pointwise equality
`gs = g` on `U`) is false at `Omega = univ`, `g = singletonSpike`, `U = univ`, `h = 0`. -/
theorem mutant_raw_g_conclusion_false1066 :
    ¬ (∀ (Omega : Set SpatialPoint), IsOpen Omega →
        ∀ (g : SpatialPoint → ℝ), LocallyIntegrableOn g Omega volume →
        (∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
          x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
          (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
            HasCompactSupport phi → tsupport phi ⊆ U →
            (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z)) →
        ∃ gs : SpatialPoint → ℝ,
          (∀ z ∉ Omega, gs z = 0) ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
          (∀ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
            IsOpen U → U ⊆ Omega → ContDiffOn ℝ (∞ : WithTop ℕ∞) h U →
            (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
              HasCompactSupport phi → tsupport phi ⊆ U →
              (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z) →
            Set.EqOn gs g U)) := by
  intro hm
  rcases hm univ isOpen_univ singletonSpike locallyIntegrableOn_singletonSpike_univ1063
      hloc_singletonSpike_univ1066 with ⟨gs, _, hgs_smooth, hgs_eq_g_all⟩
  have hgs_eq_g : Set.EqOn gs singletonSpike univ :=
    hgs_eq_g_all univ (fun _ => 0) isOpen_univ Subset.rfl contDiffOn_const
      (fun phi _ _ _ => integral_zero_mul_eq_singletonSpike_mul1063 phi)
  have hgs_pair : ∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
      HasCompactSupport phi → tsupport phi ⊆ univ →
      (∫ z : SpatialPoint, gs z * phi z) = ∫ z : SpatialPoint, singletonSpike z * phi z := by
    intro phi _ _ _
    congr 1
    ext z
    rw [hgs_eq_g (mem_univ z)]
  have h0_eq_gs : Set.EqOn (fun _ : SpatialPoint => (0 : ℝ)) gs (univ ∩ univ) :=
    KerRealSmoothPatchOverlap1063.smooth_patch_overlap univ univ isOpen_univ isOpen_univ
      singletonSpike (fun _ => 0) gs
      locallyIntegrableOn_singletonSpike_univ1063 locallyIntegrableOn_singletonSpike_univ1063
      contDiffOn_const hgs_smooth
      (fun phi _ _ _ => integral_zero_mul_eq_singletonSpike_mul1063 phi)
      hgs_pair
  exact not_eqOn_zero_singletonSpike_univ1063
    (fun z hz => (h0_eq_gs hz).trans (hgs_eq_g hz.1))

/-- Semantic refutation of Mutant 2 (`mutant-drop-valid-patch-pairing`): dropping the local
test-pairing requirement on `(U, h)` in the conclusion (weakening it to `True`) is refuted by
incompatible constant local representatives `0` and `1` on the nonempty patch `univ`. -/
theorem mutant_drop_valid_patch_pairing_false1066 :
    ¬ (∀ (Omega : Set SpatialPoint), IsOpen Omega →
        ∀ (g : SpatialPoint → ℝ), LocallyIntegrableOn g Omega volume →
        (∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
          x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
          (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
            HasCompactSupport phi → tsupport phi ⊆ U →
            (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z)) →
        ∃ gs : SpatialPoint → ℝ,
          (∀ z ∉ Omega, gs z = 0) ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
          (∀ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
            IsOpen U → U ⊆ Omega → ContDiffOn ℝ (∞ : WithTop ℕ∞) h U →
            True →
            Set.EqOn gs h U)) := by
  intro hm
  rcases hm univ isOpen_univ (fun _ => 1) (locallyIntegrableOn_const 1)
      (hloc_const_one1066 univ isOpen_univ) with ⟨gs, _, _, hgs_eqOn⟩
  have h0 : gs 0 = 0 :=
    hgs_eqOn univ (fun _ => 0) isOpen_univ Subset.rfl contDiffOn_const trivial (mem_univ 0)
  have h1 : gs 0 = 1 :=
    hgs_eqOn univ (fun _ => 1) isOpen_univ Subset.rfl contDiffOn_const trivial (mem_univ 0)
  have h01 : (0 : ℝ) = 1 := h0.symm.trans h1
  norm_num at h01

/-- Semantic refutation of Mutant 3 (`mutant-drop-valid-patch-smoothness`): weakening
`ContDiffOn ℝ (∞ : WithTop ℕ∞) h U` in the valid-patch quantifier to `LocallyIntegrableOn h U volume`
while keeping test pairings is false at `Omega = univ`, `g = singletonSpike`, comparing
`h = 0` and `h = singletonSpike`. -/
theorem mutant_drop_valid_patch_smoothness_false1066 :
    ¬ (∀ (Omega : Set SpatialPoint), IsOpen Omega →
        ∀ (g : SpatialPoint → ℝ), LocallyIntegrableOn g Omega volume →
        (∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
          x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
          (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
            HasCompactSupport phi → tsupport phi ⊆ U →
            (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z)) →
        ∃ gs : SpatialPoint → ℝ,
          (∀ z ∉ Omega, gs z = 0) ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
          (∀ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
            IsOpen U → U ⊆ Omega → LocallyIntegrableOn h U volume →
            (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
              HasCompactSupport phi → tsupport phi ⊆ U →
              (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z) →
            Set.EqOn gs h U)) := by
  intro hm
  rcases hm univ isOpen_univ singletonSpike locallyIntegrableOn_singletonSpike_univ1063
      hloc_singletonSpike_univ1066 with ⟨gs, _, _, hgs_eqOn⟩
  have heq0 : Set.EqOn gs (fun _ : SpatialPoint => (0 : ℝ)) univ :=
    hgs_eqOn univ (fun _ => 0) isOpen_univ Subset.rfl (locallyIntegrableOn_const 0)
      (fun phi _ _ _ => integral_zero_mul_eq_singletonSpike_mul1063 phi)
  have heq_spike : Set.EqOn gs singletonSpike univ :=
    hgs_eqOn univ singletonSpike isOpen_univ Subset.rfl locallyIntegrableOn_singletonSpike_univ1063
      (fun _ _ _ _ => rfl)
  exact not_eqOn_zero_singletonSpike_univ1063
    (fun z hz => (heq0 hz.1).symm.trans (heq_spike hz.2))

/-- Semantic refutation of Mutant 4 (`mutant-zero-everywhere-clause`): strengthening the exterior
vanishing clause `∀ z ∉ Omega, gs z = 0` to `∀ z : SpatialPoint, gs z = 0` is false at
`Omega = univ`, `g = 1`, `h = 1`. -/
theorem mutant_zero_everywhere_clause_false1066 :
    ¬ (∀ (Omega : Set SpatialPoint), IsOpen Omega →
        ∀ (g : SpatialPoint → ℝ), LocallyIntegrableOn g Omega volume →
        (∀ x ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
          x ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
          (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
            HasCompactSupport phi → tsupport phi ⊆ U →
            (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z)) →
        ∃ gs : SpatialPoint → ℝ,
          (∀ z : SpatialPoint, gs z = 0) ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
          (∀ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
            IsOpen U → U ⊆ Omega → ContDiffOn ℝ (∞ : WithTop ℕ∞) h U →
            (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
              HasCompactSupport phi → tsupport phi ⊆ U →
              (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z) →
            Set.EqOn gs h U)) := by
  intro hm
  rcases hm univ isOpen_univ (fun _ => 1) (locallyIntegrableOn_const 1)
      (hloc_const_one1066 univ isOpen_univ) with ⟨gs, hgs0, _, hgs_eqOn⟩
  have h1 : gs 0 = 1 :=
    hgs_eqOn univ (fun _ => 1) isOpen_univ Subset.rfl contDiffOn_const
      (fun _ _ _ _ => rfl) (mem_univ 0)
  have h01 : (0 : ℝ) = 1 := (hgs0 0).symm.trans h1
  norm_num at h01

end KerRealSmoothRepresentativeGlue1066Consumer
