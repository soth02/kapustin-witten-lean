import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace KerRealFixedCutoffs934
abbrev Z := Fin 3 → ℝ
noncomputable def radiusSq (z : Z) : ℝ := ∑ j : Fin 3, (z j)^2
noncomputable def radius (z : Z) : ℝ := Real.sqrt (radiusSq z)
noncomputable def innerRadius (i : Fin 2) : ℝ := if i = 0 then 3/4 else 1/2
noncomputable def outerRadius (i : Fin 2) : ℝ := if i = 0 then 7/8 else 11/16
noncomputable def cutoff (i : Fin 2) (z : Z) : ℝ :=
  expNegInvGlue ((outerRadius i)^2 - radiusSq z) /
    (expNegInvGlue ((outerRadius i)^2 - radiusSq z) +
     expNegInvGlue (radiusSq z - (innerRadius i)^2))
noncomputable def coordDeriv (f : Z → ℝ) (z : Z) (j : Fin 3) : ℝ :=
  deriv (fun t => f (Function.update z j t)) (z j)
noncomputable def gradientLength (i : Fin 2) (z : Z) : ℝ :=
  Real.sqrt (∑ j : Fin 3, (coordDeriv (cutoff i) z j)^2)

open Set Filter
open scoped Topology

theorem radii (i : Fin 2) : 0 < innerRadius i ∧ innerRadius i < outerRadius i := by
  fin_cases i <;> norm_num [innerRadius, outerRadius]

theorem radiusSq_nonneg (z : Z) : 0 ≤ radiusSq z :=
  Finset.sum_nonneg fun j _ => sq_nonneg (z j)

theorem radius_sq (z : Z) : radius z ^ 2 = radiusSq z :=
  Real.sq_sqrt (radiusSq_nonneg z)

theorem radius_le_iff (z : Z) {b : ℝ} (hb : 0 ≤ b) :
    radius z ≤ b ↔ radiusSq z ≤ b^2 := by
  exact Real.sqrt_le_iff.trans (and_iff_right hb)

theorem radiusSq_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) radiusSq := by
  unfold radiusSq
  exact ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2

theorem radius_continuous : Continuous radius :=
  Real.continuous_sqrt.comp radiusSq_smooth.continuous

theorem denominator_pos (i : Fin 2) (z : Z) :
    0 < expNegInvGlue ((outerRadius i)^2 - radiusSq z) +
      expNegInvGlue (radiusSq z - (innerRadius i)^2) := by
  have h := radii i
  have hab : (innerRadius i)^2 < (outerRadius i)^2 := by nlinarith
  by_cases hz : radiusSq z < (outerRadius i)^2
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (sub_pos.mpr hz))
      (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
      (expNegInvGlue.pos_of_pos (by linarith))

theorem cutoff_smooth (i : Fin 2) : ContDiff ℝ (∞ : WithTop ℕ∞) (cutoff i) := by
  have hA : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z => expNegInvGlue ((outerRadius i)^2 - radiusSq z)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub radiusSq_smooth)
  have hB : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z => expNegInvGlue (radiusSq z - (innerRadius i)^2)) :=
    expNegInvGlue.contDiff.comp (radiusSq_smooth.sub contDiff_const)
  exact hA.div (hA.add hB) fun z => (denominator_pos i z).ne'

theorem cutoff_range (i : Fin 2) (z : Z) : 0 ≤ cutoff i z ∧ cutoff i z ≤ 1 := by
  constructor
  · exact div_nonneg (expNegInvGlue.nonneg _) (denominator_pos i z).le
  · exact (div_le_one (denominator_pos i z)).mpr
      (le_add_of_nonneg_right (expNegInvGlue.nonneg _))

theorem cutoff_one_sq (i : Fin 2) (z : Z) (hz : radiusSq z ≤ (innerRadius i)^2) :
    cutoff i z = 1 := by
  unfold cutoff
  rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hz), add_zero, div_self]
  exact (expNegInvGlue.pos_of_pos (by have h := radii i; nlinarith)).ne'

theorem cutoff_plateau (i : Fin 2) (z : Z) (hz : radius z ≤ innerRadius i) :
    cutoff i z = 1 :=
  cutoff_one_sq i z ((radius_le_iff z (radii i).1.le).mp hz)

theorem cutoff_zero_iff (i : Fin 2) (z : Z) :
    cutoff i z = 0 ↔ (outerRadius i)^2 ≤ radiusSq z := by
  unfold cutoff
  rw [div_eq_zero_iff, or_iff_left (denominator_pos i z).ne',
    expNegInvGlue.zero_iff_nonpos, sub_nonpos]

theorem coordDeriv_eq_fderiv (i : Fin 2) (z : Z) (j : Fin 3) :
    coordDeriv (cutoff i) z j = fderiv ℝ (cutoff i) z (Pi.single j 1) := by
  have hf : HasFDerivAt (cutoff i) (fderiv ℝ (cutoff i) z) z :=
    ((cutoff_smooth i).differentiable (by simp) z).hasFDerivAt
  have h : HasDerivAt (fun t : ℝ => cutoff i (Function.update z j t))
      (fderiv ℝ (cutoff i) z (Pi.single j 1)) (z j) := by
    exact hf.comp_hasDerivAt_of_eq (z j) (hasDerivAt_update z j (z j)) (by simp)
  simpa [coordDeriv] using h.deriv

theorem coordDeriv_continuous (i : Fin 2) (j : Fin 3) :
    Continuous (fun z => coordDeriv (cutoff i) z j) := by
  simp_rw [coordDeriv_eq_fderiv]
  exact ((cutoff_smooth i).fderiv_right (m := 0) (by simp)).continuous.clm_apply
    continuous_const

theorem gradient_continuous (i : Fin 2) : Continuous (gradientLength i) := by
  apply Real.continuous_sqrt.comp
  exact continuous_finset_sum _ fun j _ => (coordDeriv_continuous i j).pow 2

theorem radiusSq_smul (t : ℝ) (z : Z) : radiusSq (t • z) = t^2 * radiusSq z := by
  simp [radiusSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem support_exact (i : Fin 2) :
    tsupport (cutoff i) = {z : Z | radius z ≤ outerRadius i} := by
  have hb : 0 < outerRadius i := lt_trans (radii i).1 (radii i).2
  have hclosed : IsClosed {z : Z | radius z ≤ outerRadius i} :=
    isClosed_le radius_continuous continuous_const
  apply Subset.antisymm
  · apply closure_minimal _ hclosed
    intro z hz
    apply (radius_le_iff z hb.le).mpr
    exact le_of_lt (lt_of_not_ge (mt (cutoff_zero_iff i z).mpr hz))
  · intro z hz
    have hzsq := (radius_le_iff z hb.le).mp hz
    have hpath : Continuous (fun t : ℝ => t • z) := continuous_id.smul continuous_const
    have hcl : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨by norm_num, le_rfl⟩
    have hmem := mem_closure_image hpath.continuousAt hcl
    simp only [one_smul] at hmem
    apply closure_mono (t := Function.support (cutoff i)) _ hmem
    rintro _ ⟨t, ht, rfl⟩
    change cutoff i (t • z) ≠ 0
    rw [ne_eq, cutoff_zero_iff, radiusSq_smul]
    have ht2 : t^2 < 1 := by nlinarith [ht.1, ht.2]
    have hnon := radiusSq_nonneg z
    have hbound : t^2 * radiusSq z ≤ t^2 * (outerRadius i)^2 :=
      mul_le_mul_of_nonneg_left hzsq (sq_nonneg t)
    nlinarith [sq_pos_of_pos hb]

theorem outer_ball_compact (i : Fin 2) :
    IsCompact {z : Z | radius z ≤ outerRadius i} := by
  have hb : 0 < outerRadius i := lt_trans (radii i).1 (radii i).2
  apply (isCompact_Icc : IsCompact (Icc (fun _ : Fin 3 => -outerRadius i)
      (fun _ : Fin 3 => outerRadius i))).of_isClosed_subset
      (isClosed_le radius_continuous continuous_const)
  intro z hz
  have hzsq := (radius_le_iff z hb.le).mp hz
  have hj (j : Fin 3) : (z j)^2 ≤ radiusSq z :=
    Finset.single_le_sum (fun k _ => sq_nonneg (z k)) (Finset.mem_univ j)
  constructor
  · intro j
    change -outerRadius i ≤ z j
    have h := hj j
    nlinarith
  · intro j
    change z j ≤ outerRadius i
    have h := hj j
    nlinarith

theorem cutoff_compact (i : Fin 2) : HasCompactSupport (cutoff i) := by
  change IsCompact (tsupport (cutoff i))
  rw [support_exact]
  exact outer_ball_compact i

theorem coordDeriv_zero_inner (i : Fin 2) (z : Z) (j : Fin 3)
    (hz : radius z < innerRadius i) : coordDeriv (cutoff i) z j = 0 := by
  rw [coordDeriv_eq_fderiv]
  have h : cutoff i =ᶠ[𝓝 z] (fun _ : Z => (1 : ℝ)) := by
    filter_upwards [radius_continuous.continuousAt (gt_mem_nhds hz)] with w hw
    exact cutoff_plateau i w hw.le
  rw [h.fderiv_eq]
  simp

theorem coordDeriv_zero_outer (i : Fin 2) (z : Z) (j : Fin 3)
    (hz : outerRadius i < radius z) : coordDeriv (cutoff i) z j = 0 := by
  rw [coordDeriv_eq_fderiv]
  have hb : 0 < outerRadius i := lt_trans (radii i).1 (radii i).2
  have h : cutoff i =ᶠ[𝓝 z] (fun _ : Z => (0 : ℝ)) := by
    filter_upwards [radius_continuous.continuousAt (lt_mem_nhds hz)] with w hw
    apply (cutoff_zero_iff i w).mpr
    change outerRadius i < radius w at hw
    have hwsq := radius_sq w
    nlinarith
  rw [h.fderiv_eq]
  simp

theorem derivative_support (i : Fin 2) (j : Fin 3) :
    tsupport (fun z => coordDeriv (cutoff i) z j) ⊆
      {z : Z | innerRadius i ≤ radius z ∧ radius z ≤ outerRadius i} := by
  apply closure_minimal
  · intro z hz
    constructor
    · exact le_of_not_gt fun h => hz (coordDeriv_zero_inner i z j h)
    · exact le_of_not_gt fun h => hz (coordDeriv_zero_outer i z j h)
  · exact (isClosed_le continuous_const radius_continuous).inter
      (isClosed_le radius_continuous continuous_const)

theorem gradient_zero_outer (i : Fin 2) (z : Z) (hz : outerRadius i < radius z) :
    gradientLength i z = 0 := by
  simp [gradientLength, coordDeriv_zero_outer i z _ hz]

theorem gradient_maximum (i : Fin 2) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ z : Z, gradientLength i z ≤ M) ∧
      ∃ z0 : Z, radius z0 ≤ outerRadius i ∧ gradientLength i z0 = M := by
  have hb : 0 < outerRadius i := lt_trans (radii i).1 (radii i).2
  have hn : ({z : Z | radius z ≤ outerRadius i} : Set Z).Nonempty := by
    refine ⟨0, ?_⟩
    simpa [radius, radiusSq] using hb.le
  obtain ⟨z0, hz0, hmax⟩ := (outer_ball_compact i).exists_isMaxOn hn
    (gradient_continuous i).continuousOn
  refine ⟨gradientLength i z0, Real.sqrt_nonneg _, ?_, z0, hz0, rfl⟩
  intro z
  by_cases hz : radius z ≤ outerRadius i
  · exact hmax hz
  · rw [gradient_zero_outer i z (lt_of_not_ge hz)]
    exact Real.sqrt_nonneg _

theorem fixed_cutoff (i : Fin 2) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (cutoff i) ∧
    HasCompactSupport (cutoff i) ∧
    (∀ z : Z, 0 ≤ cutoff i z ∧ cutoff i z ≤ 1) ∧
    (∀ z : Z, radius z ≤ innerRadius i → cutoff i z = 1) ∧
    tsupport (cutoff i) = {z : Z | radius z ≤ outerRadius i} ∧
    (∀ j : Fin 3, tsupport (fun z => coordDeriv (cutoff i) z j) ⊆
      {z : Z | innerRadius i ≤ radius z ∧ radius z ≤ outerRadius i}) ∧
    ∃ M : ℝ, 0 ≤ M ∧ (∀ z : Z, gradientLength i z ≤ M) ∧
      ∃ z0 : Z, radius z0 ≤ outerRadius i ∧ gradientLength i z0 = M := by
  exact ⟨cutoff_smooth i, cutoff_compact i, cutoff_range i, cutoff_plateau i,
    support_exact i, derivative_support i, gradient_maximum i⟩

end KerRealFixedCutoffs934

