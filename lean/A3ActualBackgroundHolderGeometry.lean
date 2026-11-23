import A3RotationHolder
import A3InitialHolderData
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace KWA3ActualBackgroundHolderGeometry
open Set Metric KWTargetPerturbation KWTargetApproximation KWA3HolderSpace
open KWA3InitialHolderData
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LocallyCompactSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A compact set need not be convex. A compact buffer handles near pairs,
and the value bound handles pairs separated by more than the buffer width. -/
theorem compact_smooth_lipschitz (U K : Set E) (f : E→F)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U) (hf : ContDiffOn ℝ 1 f U) :
    ∃ C : ℝ,0≤C ∧ (∀p∈K,‖f p‖≤C) ∧
      ∀p∈K,∀q∈K,‖f p-f q‖≤C*dist p q := by
  obtain ⟨r,hr,hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨t,ht,htK⟩ := hK.exists_isCompact_cthickening
  let e := min r t
  have he : 0<e := lt_min hr ht
  have hbuf : IsCompact (cthickening e K) := htK.of_isClosed_subset
    isClosed_cthickening (cthickening_mono (min_le_right r t) K)
  have hbu : cthickening e K⊆U := (cthickening_mono (min_le_left r t) K).trans hrU
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKU)
  obtain ⟨B,hB⟩ := hbuf.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hbu)
  let C := max 0 (max A (max B (2*A/e)))
  have hC : 0≤C := le_max_left _ _
  have hAC : A≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : B≤C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hfar : 2*A/e≤C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,hC,fun p hp=>(hA p hp).trans hAC,?_⟩
  intro p hp q hq
  by_cases hnear : dist p q<e
  · have hsub : ball p e⊆cthickening e K := by
      intro z hz
      exact mem_cthickening_of_dist_le z p e K hp (mem_ball.mp hz).le
    have hdiff (z : E) (hz : z∈ball p e) : DifferentiableAt ℝ f z :=
      ((hf z (hbu (hsub hz))).differentiableWithinAt (by norm_num)).differentiableAt
        (hU.mem_nhds (hbu (hsub hz)))
    have hn := (convex_ball p e).norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun z hz=>(hB z (hsub hz)).trans hBC)
      (show q∈ball p e by simpa [dist_comm] using hnear) (mem_ball_self he)
    simpa [dist_eq_norm] using hn
  · have hdist : e≤dist p q := le_of_not_gt hnear
    calc
      ‖f p-f q‖ ≤ ‖f p‖+‖f q‖ := norm_sub_le _ _
      _ ≤ 2*A := by linarith [hA p hp,hA q hq]
      _ ≤ C*e := (div_le_iff₀ he).mp hfar
      _ ≤ C*dist p q := mul_le_mul_of_nonneg_left hdist hC

/-- Actual smooth coefficients on a compact full-coordinate buffer have
order-zero membership on every positive-height subpatch. -/
theorem compact_coefficient_holder (U K Ω : Set Point) (f : Point→F)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (hf : ContDiffOn ℝ 1 f U) (hsub : Ω⊆K) (hΩ : HeightPatch Ω)
    (gamma : ℝ) (hg : 0<gamma) (hg1 : gamma≤1) :
    WeightedHolderOn Ω 0 gamma f := by
  obtain ⟨C,hC,hval,hlip⟩ := compact_smooth_lipschitz U K f hU hK hKU hf
  refine ⟨C,hC,?_,?_⟩
  · intro p hp
    simpa [normalizedField] using hval p (hsub hp)
  · intro p hp q hq hpq
    simp only [normalizedField,neg_zero,Real.rpow_zero,one_smul]
    have hy := hΩ p hp
    have hr : 0≤dist p q/p 3 := div_nonneg dist_nonneg hy.1.le
    have hr1 : dist p q/p 3≤1 := (div_le_iff₀ hy.1).mpr (by
      simpa using hpq.trans (half_le_self hy.1.le))
    have hd : dist p q≤dist p q/p 3 := (le_div_iff₀ hy.1).mpr
      (mul_le_of_le_one_right dist_nonneg hy.2)
    have hpow : dist p q/p 3≤(dist p q/p 3)^gamma := by
      by_cases hz : dist p q/p 3=0
      · simp [hz,Real.zero_rpow hg.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hr (Ne.symm hz)) hr1 hg1
    exact (hlip p (hsub hp) q (hsub hq)).trans
      (mul_le_mul_of_nonneg_left (hd.trans hpow) hC)

def closedHeightWindow (K : Set BoundaryPoint) : Set Point :=
  {p | boundaryPoint p∈K ∧ p 3∈Icc (0:ℝ) 1}

theorem closedHeightWindow_compact (K : Set BoundaryPoint) (hK : IsCompact K) :
    IsCompact (closedHeightWindow K) := by
  have he : closedHeightWindow K =
      (fun q : BoundaryPoint×ℝ=>extendPoint q.1 q.2) '' (K×ˢIcc (0:ℝ) 1) := by
    ext p
    constructor
    · intro hp
      refine ⟨(boundaryPoint p,p 3),hp,?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨⟨q,y⟩,hq,rfl⟩
      have hq' : boundaryPoint (extendPoint q y)=q := by
        ext i; fin_cases i <;> rfl
      change boundaryPoint (extendPoint q y)∈K ∧ y∈Icc (0:ℝ) 1
      rw [hq']
      exact hq
  rw [he]
  apply (hK.prod isCompact_Icc).image
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun q : BoundaryPoint×ℝ=>q.1 0)
    exact (continuous_apply 0).comp continuous_fst
  · change Continuous (fun q : BoundaryPoint×ℝ=>q.1 1)
    exact (continuous_apply 1).comp continuous_fst
  · change Continuous (fun q : BoundaryPoint×ℝ=>q.1 2)
    exact (continuous_apply 2).comp continuous_fst
  · exact continuous_snd

theorem heightWindow_subset_closed (K : Set BoundaryPoint) (eta : ℝ) (he : eta≤1) :
    heightWindow K eta⊆closedHeightWindow K :=
  fun _ hp=>⟨hp.1,hp.2.1.le,hp.2.2.le.trans he⟩

end KWA3ActualBackgroundHolderGeometry
