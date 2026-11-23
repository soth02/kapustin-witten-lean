import A3OrdinaryPatchCutoff

noncomputable section
namespace KWA3OrdinaryPatchFamily
open KWTargetPerturbation KWTargetApproximation KWA3HolderSpace
open KWA3OrdinaryPatchGeometry KWA3OrdinaryPatchCutoff KWA3OrdinaryStep
open Set Metric
open scoped ContDiff

/-- The containing compact window is chosen before the height cap and the
finite depth. All cutoffs are ambient smooth with compact support, and use
the literal canonical gradient in OrdinaryCutoff. -/
theorem nested_cutoff_family (K O : Set BoundaryPoint) (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K⊆O) (gamma : ℝ) (hg : 0<gamma) (hg1 : gamma≤1) :
    ∃ Qstar : Set BoundaryPoint, IsCompact Qstar ∧ Qstar⊆O ∧
      ∀ cap : ℝ, 0<cap → ∀ N : ℕ,
      ∃ h : ℝ, 0<h ∧ h≤cap ∧ h≤1 ∧ ∃ Ω : ℕ→Set Point,
        (∀ n, HeightPatch (Ω n) ∧ IsOpen (halfSpace \ Ω n) ∧
          ∀ p∈Ω n, boundaryPoint p∈Qstar) ∧
        (∀ n, Ω (n+1)⊆Ω n) ∧
        (∀ n,∀ p∈Ω n,p 3≤cap) ∧ patch K h⊆Ω N ∧
        (∀ n, ∃ c : OrdinaryCutoff (Ω n) (Ω (n+1)) gamma,
          ContDiff ℝ (∞ : WithTop ℕ∞) c.chi ∧ HasCompactSupport c.chi ∧
          tsupport c.chi⊆{p | boundaryPoint p∈Qstar ∧ p 3≤1}) := by
  obtain ⟨r,hr,hrc,hro⟩ := compact_buffer K O hK hO hKO
  refine ⟨cthickening r K,hrc,hro,?_⟩
  intro cap hcap N
  let t := min cap 1
  have ht : 0<t := lt_min hcap zero_lt_one
  let Ω := fun n => patch (cthickening (radius r n) K) (radius t n)
  have hheight (n : ℕ) : radius t n≤1 :=
    (radius_le t ht.le n).trans (min_le_right _ _)
  have hcomp (n : ℕ) : IsCompact (cthickening (radius r n) K) :=
    hrc.of_isClosed_subset isClosed_cthickening (cthickening_mono (radius_le r hr.le n) K)
  refine ⟨radius t N,radius_pos t ht N,
    (radius_le t ht.le N).trans (min_le_left _ _),hheight N,Ω,?_,?_,?_,?_,?_⟩
  · intro n
    refine ⟨patch_height _ _ (hheight n),patch_complement_open _ _ isClosed_cthickening,?_⟩
    intro p hp
    exact cthickening_mono (radius_le r hr.le n) K hp.1
  · intro n
    exact patch_mono (cthickening_mono (radius_lt r hr n).le K) (radius_lt t ht n).le
  · intro n p hp
    exact hp.2.2.trans ((radius_le t ht.le n).trans (min_le_left _ _))
  · exact patch_mono (self_subset_cthickening K) le_rfl
  · intro n
    obtain ⟨c,hc,hcc,hcs⟩ := between_patches K (radius r n) (radius r (n+1))
      (radius t n) (radius t (n+1)) gamma (radius_pos r hr n) (radius_lt r hr n)
      (hcomp n) (radius_lt t ht n) (hheight n) hg hg1
    refine ⟨c,hc,hcc,?_⟩
    intro p hp
    have hs := hcs hp
    exact ⟨cthickening_mono (radius_le r hr.le n) K hs.1,hs.2⟩

end KWA3OrdinaryPatchFamily
