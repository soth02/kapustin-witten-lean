import A3OrdinaryPatchGeometry
import A3LocalSmoothTests

noncomputable section
namespace KWA3OrdinaryPatchCutoff
open KWTargetPerturbation KWTargetApproximation KWA3HolderSpace
open KWA3ActualBackgroundHolderGeometry KWA3OrdinaryPatchGeometry
open KWA3OrdinaryParametrix KWA3OrdinaryStep KWA3StaticCommutator
open KWA3CoreIBP KWA3SmoothCoreTools Set Metric
open KWStaticKWDerivatives (coordDeriv)
open scoped ContDiff Manifold

theorem compact_smooth_cutoff (K U : Set Point) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K⊆U) :
    ∃ c : Point→ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) c ∧
      HasCompactSupport c ∧ tsupport c⊆U ∧ (∀p∈K,c p=1) := by
  obtain ⟨r,hr,hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨t,ht,htK⟩ := hK.exists_isCompact_cthickening
  let e := min r t
  have he : 0<e := lt_min hr ht
  have hbuf : IsCompact (cthickening e K) := htK.of_isClosed_subset
    isClosed_cthickening (cthickening_mono (min_le_right _ _) K)
  obtain ⟨c,hc,_hc01,hcs,hc1⟩ := exists_msmooth_support_eq_eq_one_iff
    𝓘(ℝ,Point) (s:=thickening e K) isOpen_thickening hK.isClosed
      (self_subset_thickening he K)
  have hts : tsupport c⊆cthickening e K := by
    rw [tsupport,hcs]
    exact closure_minimal (thickening_subset_cthickening e K) isClosed_cthickening
  exact ⟨c,hc.contDiff,hbuf.of_isClosed_subset isClosed_closure hts,
    hts.trans ((cthickening_mono (min_le_left _ _) K).trans hrU),fun p hp=>(hc1 p).mp hp⟩

theorem cutoff_gradient_smooth (c : Point→ℝ) (hc : ContDiff ℝ (∞ : WithTop ℕ∞) c) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (cutoffGradient c) := by
  apply contDiff_pi.mpr
  intro i
  exact D_smooth c hc i

theorem cutoff_gradient_zero (c : Point→ℝ) (hc : ContDiff ℝ (∞ : WithTop ℕ∞) c)
    (p : Point) (hp : p∉tsupport c) : cutoffGradient c p=0 := by
  ext i
  change coordDeriv c p i=0
  rw [coordDeriv_eq_fderiv_at c p i (hc.differentiable (by simp) p),
    fderiv_of_not_mem_tsupport ℝ hp]
  rfl

/-- A smooth ambient cutoff is supplied between two genuinely separated
ordinary patches. The actual gradient has the same relative support. -/
theorem between_patches (K : Set BoundaryPoint) (r r' h h' gamma : ℝ)
    (hr : 0<r) (hrr : r'<r) (hcomp : IsCompact (cthickening r K))
    (hhh : h'<h) (hh1 : h≤1) (hg : 0<gamma) (hg1 : gamma≤1) :
    ∃ c : OrdinaryCutoff (patch (cthickening r K) h)
      (patch (cthickening r' K) h') gamma,
      ContDiff ℝ (∞ : WithTop ℕ∞) c.chi ∧ HasCompactSupport c.chi ∧
      tsupport c.chi⊆{p | boundaryPoint p∈cthickening r K ∧ p 3≤1} := by
  let J := cthickening r' K
  have hJ : IsCompact J := hcomp.of_isClosed_subset isClosed_cthickening
    (cthickening_mono hrr.le K)
  let Z := closedHeightWindow J ∩ {p : Point | p 3≤h'}
  have hZ : IsCompact Z := (closedHeightWindow_compact J hJ).inter_right
    (isClosed_le (continuous_apply 3) continuous_const)
  let U : Set Point := {p | boundaryPoint p∈thickening r K ∧ -1<p 3 ∧ p 3<h}
  have hbp : Continuous boundaryPoint := by
    apply continuous_pi
    intro i
    fin_cases i <;> exact continuous_apply _
  have hU : IsOpen U := (isOpen_thickening.preimage hbp).inter
    ((isOpen_lt continuous_const (continuous_apply 3)).inter
      (isOpen_lt (continuous_apply 3) continuous_const))
  have hZU : Z⊆U := by
    intro p hp
    exact ⟨cthickening_subset_thickening' hr hrr K hp.1.1,
      by linarith [hp.1.2.1],hp.2.trans_lt hhh⟩
  obtain ⟨chi,hchi,hcompact,hts,hone⟩ := compact_smooth_cutoff Z U hZ hU hZU
  have htarget : ∀p∈patch (cthickening r' K) h',chi p=1 := by
    intro p hp
    exact hone p ⟨⟨hp.1,hp.2.1.le,hp.2.2.trans (hhh.le.trans hh1)⟩,hp.2.2⟩
  have hout : ∀p∈halfSpace,p∉patch (cthickening r K) h → p∉tsupport chi := by
    intro p hp ho hmem
    have hu := hts hmem
    exact ho ⟨thickening_subset_cthickening r K hu.1,hp,hu.2.2.le⟩
  have hsub : patch (cthickening r K) h⊆closedHeightWindow (cthickening r K) :=
    fun _ hp=>⟨hp.1,hp.2.1.le,hp.2.2.trans hh1⟩
  have hholder := compact_coefficient_holder univ (closedHeightWindow (cthickening r K))
    (patch (cthickening r K) h) chi isOpen_univ
    (closedHeightWindow_compact _ hcomp) (subset_univ _)
    (hchi.of_le (by simp)).contDiffOn hsub (patch_height _ _ hh1) gamma hg hg1
  have hgrad := compact_coefficient_holder univ (closedHeightWindow (cthickening r K))
    (patch (cthickening r K) h) (cutoffGradient chi) isOpen_univ
    (closedHeightWindow_compact _ hcomp) (subset_univ _)
    ((cutoff_gradient_smooth chi hchi).of_le (by simp)).contDiffOn hsub
    (patch_height _ _ hh1) gamma hg hg1
  refine ⟨⟨chi,hchi.contDiffOn,htarget,?_,?_,hholder,hgrad⟩,hchi,hcompact,?_⟩
  · intro p hp ho
    by_contra hn
    exact hout p hp ho (subset_tsupport chi hn)
  · intro p hp ho
    exact cutoff_gradient_zero chi hchi p (hout p hp ho)
  · intro p hp
    have hu := hts hp
    exact ⟨thickening_subset_cthickening r K hu.1,hu.2.2.le.trans hh1⟩

end KWA3OrdinaryPatchCutoff
