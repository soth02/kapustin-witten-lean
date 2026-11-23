import A3ScalarSchauder
import Mathlib.Topology.Order.Compact

/-! A finite compact maximum, not a supplied uniform derivative estimate.
The auxiliary field may subsequently be the actual scalar gradient. -/
set_option autoImplicit false
noncomputable section
namespace KWScalarWeightedMaximum
open KWA3ScalarForcingHolder Set Metric

theorem exists_weighted_maximum (G : Spatial → Spatial)
    (hG : ContinuousOn G (closedBall 0 (1/8))) (hzero : 0<‖G 0‖) :
    ∃M : ℝ,0<M ∧ ∃q : Spatial,∃d : ℝ,0<d ∧ d≤1/8 ∧
      d=1/8-‖q‖ ∧ q∈scalarBall ∧ M=d*‖G q‖ ∧
      (1/8)*‖G 0‖≤M ∧
      ∀theta : ℝ,0<theta → theta≤1 → ∀z∈scalarBall,
        q+(theta*d) • z∈closedBall 0 (1/8) ∧
        (theta*d)*‖G (q+(theta*d) • z)‖≤2*theta*M := by
  let R : ℝ := 1/8
  let K : Set Spatial := closedBall 0 R
  have h0 : (0 : Spatial)∈K := by norm_num [K,R]
  have hf : ContinuousOn (fun q : Spatial=>(R-‖q‖)*‖G q‖) K :=
    (continuousOn_const.sub continuous_norm.continuousOn).mul hG.norm
  obtain ⟨q,hq,hmax⟩ := (isCompact_closedBall (0 : Spatial) R).exists_isMaxOn ⟨0,h0⟩ hf
  have hnq : ‖q‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hq
  let d := R-‖q‖
  let M := d*‖G q‖
  have hM0 : R*‖G 0‖≤M := by simpa [M,d] using hmax h0
  have hM : 0<M := lt_of_lt_of_le (mul_pos (by norm_num [R]) hzero) hM0
  have hd : 0<d := by
    have hd0 : 0≤d := sub_nonneg.mpr hnq
    by_contra h
    have he : d=0 := le_antisymm (le_of_not_gt h) hd0
    simp only [M,he,zero_mul,lt_self_iff_false] at hM
  have hdR : d≤R := sub_le_self _ (norm_nonneg _)
  have hd_eq : ‖q‖+d=R := by dsimp [d]; ring
  have hqb : q∈scalarBall := by
    change dist q 0<(1/4 : ℝ)
    rw [dist_zero_right]
    exact hnq.trans_lt (by norm_num [R])
  refine ⟨M,hM,q,d,hd,hdR,rfl,hqb,rfl,hM0,?_⟩
  intro theta ht ht1 z hz
  have hnz : ‖z‖<(1/4 : ℝ) := by simpa [scalarBall,dist_zero_right] using hz
  have htprod : 0≤theta*d := mul_nonneg ht.le hd.le
  have hqz : ‖q+(theta*d) • z‖≤‖q‖+d/4 := by
    calc
      _ ≤ ‖q‖+‖(theta*d) • z‖ := norm_add_le _ _
      _ = ‖q‖+(theta*d)*‖z‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg htprod]
      _ ≤ ‖q‖+d/4 := by
        have htd : theta*d≤d := by nlinarith
        have hh := mul_le_mul htd hnz.le (norm_nonneg _) hd.le
        linarith
  have hmem : q+(theta*d) • z∈K := by
    change dist (q+(theta*d) • z) 0≤R
    rw [dist_zero_right]
    linarith only [hqz,hd,hd_eq]
  have hlower : d/2≤R-‖q+(theta*d) • z‖ := by
    calc
      d/2 ≤ d-d/4 := by
        convert mul_le_mul_of_nonneg_right (by norm_num : (1/2 : ℝ)≤3/4) hd.le using 1 <;> ring
      _ = R-(‖q‖+d/4) := by rw [←hd_eq]; ring
      _ ≤ R-‖q+(theta*d) • z‖ := sub_le_sub_left hqz R
  have hm : (R-‖q+(theta*d) • z‖)*‖G (q+(theta*d) • z)‖≤M := hmax hmem
  have hh := (mul_le_mul_of_nonneg_right hlower (norm_nonneg _)).trans hm
  have hdouble : d*‖G (q+(theta*d) • z)‖≤2*M := by
    calc
      _ = 2*((d/2)*‖G (q+(theta*d) • z)‖) := by ring
      _ ≤ 2*M := mul_le_mul_of_nonneg_left hh (by norm_num)
  refine ⟨hmem,?_⟩
  have h := mul_le_mul_of_nonneg_left hdouble ht.le
  nlinarith

end KWScalarWeightedMaximum
