import KerRealSmoothPatchOverlap1063
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
set_option autoImplicit false
noncomputable section
namespace KerRealSmoothPatchOverlap1063Consumer
open KWA3StaticSlices MeasureTheory Set
open scoped ContDiff Classical

/-- Arbitrary-argument importer retaining every binder of `STATEMENT-SKELETON.txt`. -/
theorem smooth_patch_overlap_import
    (U1 U2 : Set SpatialPoint) (hU1 : IsOpen U1) (hU2 : IsOpen U2)
    (g h1 h2 : SpatialPoint → ℝ)
    (hg1 : LocallyIntegrableOn g U1 volume) (hg2 : LocallyIntegrableOn g U2 volume)
    (hh1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) h1 U1)
    (hh2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) h2 U2)
    (hp1 : ∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
      HasCompactSupport phi → tsupport phi ⊆ U1 →
      (∫ z : SpatialPoint, h1 z * phi z) = ∫ z : SpatialPoint, g z * phi z)
    (hp2 : ∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
      HasCompactSupport phi → tsupport phi ⊆ U2 →
      (∫ z : SpatialPoint, h2 z * phi z) = ∫ z : SpatialPoint, g z * phi z) :
    Set.EqOn h1 h2 (U1 ∩ U2) :=
  KerRealSmoothPatchOverlap1063.smooth_patch_overlap U1 U2 hU1 hU2 g h1 h2 hg1 hg2 hh1 hh2 hp1 hp2

/-- Nonzero jointly inhabited instance on `U1 = U2 = univ` with `g = h1 = h2 = 1`
(locally integrable on `univ`, not globally integrable). -/
theorem smooth_patch_overlap_univ_const_one1063 :
    Set.EqOn (fun _ : SpatialPoint => (1 : ℝ)) (fun _ : SpatialPoint => (1 : ℝ))
      ((univ : Set SpatialPoint) ∩ univ) :=
  KerRealSmoothPatchOverlap1063.smooth_patch_overlap univ univ isOpen_univ isOpen_univ
    (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (locallyIntegrableOn_const 1) (locallyIntegrableOn_const 1)
    contDiffOn_const contDiffOn_const
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-! ### Empty and disjoint open patches (no intersection nonemptiness required) -/

/-- Empty-patch boundary instance `U1 = U2 = ∅` for arbitrary total `g, h1, h2 : SpatialPoint → ℝ`. -/
theorem smooth_patch_overlap_empty1063 (g h1 h2 : SpatialPoint → ℝ) :
    Set.EqOn h1 h2 ((∅ : Set SpatialPoint) ∩ ∅) :=
  KerRealSmoothPatchOverlap1063.smooth_patch_overlap ∅ ∅ isOpen_empty isOpen_empty g h1 h2
    (fun _ hx => False.elim hx) (fun _ hx => False.elim hx)
    (fun _ hx => False.elim hx) (fun _ hx => False.elim hx)
    (fun phi _ _ hsub => by
      have hphi0 : ∀ z : SpatialPoint, phi z = 0 := by
        intro z
        by_contra hne
        exact hsub (subset_tsupport phi hne)
      simp only [hphi0, mul_zero])
    (fun phi _ _ hsub => by
      have hphi0 : ∀ z : SpatialPoint, phi z = 0 := by
        intro z
        by_contra hne
        exact hsub (subset_tsupport phi hne)
      simp only [hphi0, mul_zero])

/-- Disjoint patches `U1 = univ`, `U2 = ∅` with distinct smooth functions `h1 = 1`, `h2 = 2`. -/
theorem smooth_patch_overlap_disjoint_univ_empty1063 :
    Set.EqOn (fun _ : SpatialPoint => (1 : ℝ)) (fun _ : SpatialPoint => (2 : ℝ))
      ((univ : Set SpatialPoint) ∩ ∅) :=
  KerRealSmoothPatchOverlap1063.smooth_patch_overlap univ ∅ isOpen_univ isOpen_empty
    (fun _ => 1) (fun _ => 1) (fun _ => 2)
    (locallyIntegrableOn_const 1) (locallyIntegrableOn_const 1)
    contDiffOn_const contDiffOn_const
    (fun _ _ _ _ => rfl)
    (fun phi _ _ hsub => by
      have hphi0 : ∀ z : SpatialPoint, phi z = 0 := by
        intro z
        by_contra hne
        exact hsub (subset_tsupport phi hne)
      simp only [hphi0, mul_zero])

/-- Explicit nonempty disjoint open half-spaces `U1 = {z | z 0 < 0}` and `U2 = {z | 0 < z 0}`,
verifying that `smooth_patch_overlap` requires no overlap nonemptiness or connectedness premise. -/
theorem smooth_patch_overlap_disjoint_halfSpaces1063 :
    Set.EqOn (fun _ : SpatialPoint => (1 : ℝ)) (fun _ : SpatialPoint => (1 : ℝ))
      ({z : SpatialPoint | z 0 < 0} ∩ {z : SpatialPoint | 0 < z 0}) :=
  KerRealSmoothPatchOverlap1063.smooth_patch_overlap
    {z : SpatialPoint | z 0 < 0} {z : SpatialPoint | 0 < z 0}
    (isOpen_lt (continuous_apply 0) continuous_const)
    (isOpen_lt continuous_const (continuous_apply 0))
    (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (locallyIntegrableOn_const 1) (locallyIntegrableOn_const 1)
    contDiffOn_const contDiffOn_const
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-! ### Singleton spike fixture and semantic refutations of mutated headers -/

/-- The singleton spike `g(z) = if z = 0 then 1 else 0` on `SpatialPoint`. -/
noncomputable def singletonSpike (z : SpatialPoint) : ℝ :=
  if z = 0 then 1 else 0

/-- At `0 : SpatialPoint`, `singletonSpike 0 = 1`. -/
theorem singletonSpike_zero1063 : singletonSpike 0 = 1 := by
  simp [singletonSpike]

/-- At `z ≠ 0`, `singletonSpike z = 0`. -/
theorem singletonSpike_of_ne_zero1063 {z : SpatialPoint} (hz : z ≠ 0) :
    singletonSpike z = 0 := by
  simp [singletonSpike, hz]

/-- Pointwise discrepancy at the origin between `0` and `singletonSpike`. -/
theorem zero_ne_singletonSpike_zero1063 : (0 : ℝ) ≠ singletonSpike 0 := by
  rw [singletonSpike_zero1063]
  norm_num

/-- Almost every point in `SpatialPoint = Fin 3 → ℝ` is nonzero for `volume`. -/
theorem ae_ne_zero1063 : ∀ᵐ z : SpatialPoint ∂volume, z ≠ 0 := by
  filter_upwards [(countable_singleton (0 : SpatialPoint)).ae_not_mem
    (volume : Measure SpatialPoint)] with z hz h0
  exact hz (mem_singleton_iff.mpr h0)

/-- `singletonSpike` vanishes `volume`-almost-everywhere on `SpatialPoint`. -/
theorem singletonSpike_ae_eq_zero1063 :
    singletonSpike =ᵐ[volume] (fun _ : SpatialPoint => (0 : ℝ)) := by
  filter_upwards [ae_ne_zero1063] with z hz
  exact singletonSpike_of_ne_zero1063 hz

/-- `singletonSpike` is globally integrable for `volume`. -/
theorem integrable_singletonSpike1063 : Integrable singletonSpike volume :=
  (integrable_zero SpatialPoint ℝ volume).congr singletonSpike_ae_eq_zero1063.symm

/-- `singletonSpike` is locally integrable on `univ` for `volume`. -/
theorem locallyIntegrableOn_singletonSpike_univ1063 :
    LocallyIntegrableOn singletonSpike univ volume :=
  integrable_singletonSpike1063.locallyIntegrable.locallyIntegrableOn univ

/-- Pairings of `0` and `singletonSpike` against any test `phi` agree. -/
theorem integral_zero_mul_eq_singletonSpike_mul1063 (phi : SpatialPoint → ℝ) :
    (∫ z : SpatialPoint, (0 : ℝ) * phi z) =
      ∫ z : SpatialPoint, singletonSpike z * phi z := by
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero1063] with z hz
  rw [singletonSpike_of_ne_zero1063 hz]

/-- Concrete application of `smooth_patch_overlap` with `g = singletonSpike` and `h1 = h2 = 0`
on `U1 = U2 = univ`: `h1` and `h2` agree everywhere on `univ ∩ univ` even though `g(0) = 1 ≠ 0`. -/
theorem smooth_patch_overlap_univ_zero_singletonSpike1063 :
    Set.EqOn (fun _ : SpatialPoint => (0 : ℝ)) (fun _ : SpatialPoint => (0 : ℝ))
      ((univ : Set SpatialPoint) ∩ univ) :=
  KerRealSmoothPatchOverlap1063.smooth_patch_overlap univ univ isOpen_univ isOpen_univ
    singletonSpike (fun _ => 0) (fun _ => 0)
    locallyIntegrableOn_singletonSpike_univ1063 locallyIntegrableOn_singletonSpike_univ1063
    contDiffOn_const contDiffOn_const
    (fun phi _ _ _ => integral_zero_mul_eq_singletonSpike_mul1063 phi)
    (fun phi _ _ _ => integral_zero_mul_eq_singletonSpike_mul1063 phi)

/-- Pointwise agreement `Set.EqOn 0 singletonSpike (univ ∩ univ)` is false at `z = 0`. -/
theorem not_eqOn_zero_singletonSpike_univ1063 :
    ¬ Set.EqOn (fun _ : SpatialPoint => (0 : ℝ)) singletonSpike
        ((univ : Set SpatialPoint) ∩ univ) := by
  intro heq
  exact zero_ne_singletonSpike_zero1063 (heq ⟨mem_univ 0, mem_univ 0⟩)

/-- Semantic refutation of Mutant 1 (`mutant-raw-g-conclusion`): replacing the conclusion
`Set.EqOn h1 h2 (U1 ∩ U2)` with `Set.EqOn h1 g (U1 ∩ U2)` (claiming pointwise equality with raw `g`)
is false at `U1 = U2 = univ`, `g = singletonSpike`, `h1 = h2 = 0`. -/
theorem mutant_raw_g_conclusion_false1063 :
    ¬ (∀ (U1 U2 : Set SpatialPoint), IsOpen U1 → IsOpen U2 →
        ∀ (g h1 h2 : SpatialPoint → ℝ),
        LocallyIntegrableOn g U1 volume → LocallyIntegrableOn g U2 volume →
        ContDiffOn ℝ (∞ : WithTop ℕ∞) h1 U1 → ContDiffOn ℝ (∞ : WithTop ℕ∞) h2 U2 →
        (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
          HasCompactSupport phi → tsupport phi ⊆ U1 →
          (∫ z : SpatialPoint, h1 z * phi z) = ∫ z : SpatialPoint, g z * phi z) →
        (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
          HasCompactSupport phi → tsupport phi ⊆ U2 →
          (∫ z : SpatialPoint, h2 z * phi z) = ∫ z : SpatialPoint, g z * phi z) →
        Set.EqOn h1 g (U1 ∩ U2)) := by
  intro hm
  exact not_eqOn_zero_singletonSpike_univ1063
    (hm univ univ isOpen_univ isOpen_univ singletonSpike (fun _ => 0) (fun _ => 0)
      locallyIntegrableOn_singletonSpike_univ1063 locallyIntegrableOn_singletonSpike_univ1063
      contDiffOn_const contDiffOn_const
      (fun phi _ _ _ => integral_zero_mul_eq_singletonSpike_mul1063 phi)
      (fun phi _ _ _ => integral_zero_mul_eq_singletonSpike_mul1063 phi))

/-- Semantic refutation of Mutant 2 (`mutant-drop-hh2-smoothness`): weakening `hh2` from
`ContDiffOn ℝ (∞ : WithTop ℕ∞) h2 U2` to `LocallyIntegrableOn h2 U2 volume` while retaining `hp2`
is false at `U1 = U2 = univ`, `g = 0`, `h1 = 0`, `h2 = singletonSpike`. -/
theorem mutant_drop_hh2_smoothness_false1063 :
    ¬ (∀ (U1 U2 : Set SpatialPoint), IsOpen U1 → IsOpen U2 →
        ∀ (g h1 h2 : SpatialPoint → ℝ),
        LocallyIntegrableOn g U1 volume → LocallyIntegrableOn g U2 volume →
        ContDiffOn ℝ (∞ : WithTop ℕ∞) h1 U1 → LocallyIntegrableOn h2 U2 volume →
        (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
          HasCompactSupport phi → tsupport phi ⊆ U1 →
          (∫ z : SpatialPoint, h1 z * phi z) = ∫ z : SpatialPoint, g z * phi z) →
        (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
          HasCompactSupport phi → tsupport phi ⊆ U2 →
          (∫ z : SpatialPoint, h2 z * phi z) = ∫ z : SpatialPoint, g z * phi z) →
        Set.EqOn h1 h2 (U1 ∩ U2)) := by
  intro hm
  exact not_eqOn_zero_singletonSpike_univ1063
    (hm univ univ isOpen_univ isOpen_univ (fun _ => 0) (fun _ => 0) singletonSpike
      (locallyIntegrableOn_const 0) (locallyIntegrableOn_const 0)
      contDiffOn_const locallyIntegrableOn_singletonSpike_univ1063
      (fun _ _ _ _ => rfl)
      (fun phi _ _ _ => (integral_zero_mul_eq_singletonSpike_mul1063 phi).symm))

/-- Semantic refutation of Mutant 3 (`mutant-drop-hp2-pairing`): weakening `hp2` to `True` while
keeping `hh1`, `hh2` smooth and `hp1` is false at `U1 = U2 = univ`, `g = 1`, `h1 = 1`, `h2 = 2`. -/
theorem mutant_drop_hp2_false1063 :
    ¬ (∀ (U1 U2 : Set SpatialPoint), IsOpen U1 → IsOpen U2 →
        ∀ (g h1 h2 : SpatialPoint → ℝ),
        LocallyIntegrableOn g U1 volume → LocallyIntegrableOn g U2 volume →
        ContDiffOn ℝ (∞ : WithTop ℕ∞) h1 U1 → ContDiffOn ℝ (∞ : WithTop ℕ∞) h2 U2 →
        (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
          HasCompactSupport phi → tsupport phi ⊆ U1 →
          (∫ z : SpatialPoint, h1 z * phi z) = ∫ z : SpatialPoint, g z * phi z) →
        True →
        Set.EqOn h1 h2 (U1 ∩ U2)) := by
  intro hm
  have heq := hm univ univ isOpen_univ isOpen_univ (fun _ => 1) (fun _ => 1) (fun _ => 2)
    (locallyIntegrableOn_const 1) (locallyIntegrableOn_const 1)
    contDiffOn_const contDiffOn_const (fun _ _ _ _ => rfl) trivial ⟨mem_univ 0, mem_univ 0⟩
  norm_num at heq

/-- Semantic refutation of Mutant 4 (`mutant-union-conclusion`): strengthening the overlap domain
from `U1 ∩ U2` to `U1 ∪ U2` is false at `U1 = univ`, `U2 = ∅`, `g = 1`, `h1 = 1`, `h2 = 2`. -/
theorem mutant_union_conclusion_false1063 :
    ¬ (∀ (U1 U2 : Set SpatialPoint), IsOpen U1 → IsOpen U2 →
        ∀ (g h1 h2 : SpatialPoint → ℝ),
        LocallyIntegrableOn g U1 volume → LocallyIntegrableOn g U2 volume →
        ContDiffOn ℝ (∞ : WithTop ℕ∞) h1 U1 → ContDiffOn ℝ (∞ : WithTop ℕ∞) h2 U2 →
        (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
          HasCompactSupport phi → tsupport phi ⊆ U1 →
          (∫ z : SpatialPoint, h1 z * phi z) = ∫ z : SpatialPoint, g z * phi z) →
        (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
          HasCompactSupport phi → tsupport phi ⊆ U2 →
          (∫ z : SpatialPoint, h2 z * phi z) = ∫ z : SpatialPoint, g z * phi z) →
        Set.EqOn h1 h2 (U1 ∪ U2)) := by
  intro hm
  have heq := hm univ ∅ isOpen_univ isOpen_empty (fun _ => 1) (fun _ => 1) (fun _ => 2)
    (locallyIntegrableOn_const 1) (locallyIntegrableOn_const 1)
    contDiffOn_const contDiffOn_const (fun _ _ _ _ => rfl)
    (fun phi _ _ hsub => by
      have hphi0 : ∀ z : SpatialPoint, phi z = 0 := by
        intro z
        by_contra hne
        exact hsub (subset_tsupport phi hne)
      simp only [hphi0, mul_zero])
    (mem_union_left ∅ (mem_univ 0))
  norm_num at heq

end KerRealSmoothPatchOverlap1063Consumer
