import KerRealSmoothPatchOverlap1063
import Mathlib.Analysis.Calculus.ContDiff.Defs
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealSmoothRepresentativeGlue1066
theorem smooth_representative_glue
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
        Set.EqOn gs h U) := by
  classical
  choose U h hxU hU_open hU_sub hh hpair using hloc
  let gs : SpatialPoint → ℝ := fun z => if hz : z ∈ Omega then h z hz z else 0
  have hgs_ext : ∀ z ∉ Omega, gs z = 0 := by
    intro z hz
    exact dif_neg hz
  have hgs_eqOn : ∀ (V : Set SpatialPoint) (k : SpatialPoint → ℝ),
      IsOpen V → V ⊆ Omega → ContDiffOn ℝ (∞ : WithTop ℕ∞) k V →
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ V →
        (∫ z : SpatialPoint, k z * phi z) = ∫ z : SpatialPoint, g z * phi z) →
      Set.EqOn gs k V := by
    intro V k hV_open hV_sub hk hk_pair z hzV
    have hzOmega : z ∈ Omega := hV_sub hzV
    have hgs_z : gs z = h z hzOmega z := dif_pos hzOmega
    have hoverlap : Set.EqOn (h z hzOmega) k (U z hzOmega ∩ V) :=
      KerRealSmoothPatchOverlap1063.smooth_patch_overlap
        (U z hzOmega) V (hU_open z hzOmega) hV_open
        g (h z hzOmega) k
        (hg.mono_set (hU_sub z hzOmega)) (hg.mono_set hV_sub)
        (hh z hzOmega) hk
        (hpair z hzOmega) hk_pair
    exact hgs_z.trans (hoverlap ⟨hxU z hzOmega, hzV⟩)
  have hgs_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega := by
    refine contDiffOn_of_locally_contDiffOn (fun x hx => ?_)
    have heq_x : Set.EqOn gs (h x hx) (U x hx) :=
      hgs_eqOn (U x hx) (h x hx) (hU_open x hx) (hU_sub x hx) (hh x hx) (hpair x hx)
    exact ⟨U x hx, hU_open x hx, hxU x hx,
      ((hh x hx).congr heq_x).mono Set.inter_subset_right⟩
  exact ⟨gs, hgs_ext, hgs_smooth, hgs_eqOn⟩
end KerRealSmoothRepresentativeGlue1066
