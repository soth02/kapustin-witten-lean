import KWPoissonWeakDerivative

noncomputable section
open Set MeasureTheory KWCoordinateLaplacian KWMinimumTarget KWPoisson
open scoped ContDiff
set_option autoImplicit false
namespace KWPoissonBootstrap

/-- A single derivative for the ordinary weak scalar equation with continuous right side. -/
def BaseGain : Prop := ∀ (O : Set Point), IsOpen O → O⊆scalarHalfSpace →
  ∀ u g : Point→ℝ, ContinuousOn u O → ContinuousOn g O → WeakOn O u g → ContDiffOn ℝ 1 u O

theorem local_gain (base : BaseGain) : LocalGain := by
  intro O ho hO k
  induction k with
  | zero =>
    intro u g hu hg h
    exact base O ho hO u g hu hg.continuousOn h
  | succ k ih =>
    intro u g hu hg hw
    have hu1 := base O ho hO u g hu hg.continuousOn hw
    have hg1 : ContDiffOn ℝ 1 g O := hg.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    have hgd : ContDiffOn ℝ (k:WithTop ℕ∞) (fderiv ℝ g) O :=
      ((contDiffOn_succ_iff_fderiv_of_isOpen ho).mp (by simpa only [Nat.cast_add,Nat.cast_one] using hg)).2.2
    change ContDiffOn ℝ (((k+1:ℕ):WithTop ℕ∞)+1) u O
    apply (contDiffOn_succ_iff_fderiv_of_isOpen ho).mpr
    refine ⟨hu1.differentiableOn (by norm_num),by simp,contDiffOn_clm_apply.mpr fun v=>?_⟩
    exact ih _ _ (cont_dir ho hu1 v) (hgd.clm_apply contDiffOn_const) (weak_dir ho hu1 hg1 hw v)

end KWPoissonBootstrap
