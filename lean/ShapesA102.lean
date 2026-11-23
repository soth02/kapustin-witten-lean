/-
Packet 102, LANE A part 1 -- interior continuity of each of the 26 distinct
raw shapes of the accepted 097 sparse R table (plus the default zero).

No regularity, decay or coefficient premise: the only inputs are the accepted
097 table definition, continuity of `h ↦ sqrt (1 - h^2)`, and positivity of the
seven denominators (`2, h, h^2, s, s^2, s^3, h*s`) on the open interval.

`split` on the generated 133-alternative matcher is unusable (splitter
generation resets `maxHeartbeats`), so the 26 raw shapes are hoisted into
context and the 576 index pairs are discharged by definitional unfolding,
exactly as in packet 062 / branch actual-x-current-007.
-/
import RFamilyData102

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWRShapesA102

open KWRFamily102 KWPhysK2096 KWSparse097

/-- The meridian radius is strictly positive in the open interval. -/
theorem sq096_pos102 {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < sq096 x := by
  unfold sq096
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- The meridian radius is continuous. -/
theorem sq096_cont102 : Continuous (fun h : ℝ => sq096 h) := by
  unfold sq096
  exact Real.continuous_sqrt.comp (by continuity)

theorem sq096_contOn102 : ContinuousOn (fun h : ℝ => sq096 h) (Set.Ioo (0:ℝ) 1) :=
  sq096_cont102.continuousOn

theorem c0 : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Set.Ioo (0:ℝ) 1) := continuousOn_const

theorem c1 : ContinuousOn (fun h : ℝ => -h ^ 2 / (2 : ℝ) - (sq096 h) ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (1 : ℝ) / (sq096 h) ^ 2 + (2 : ℝ) * (sq096 h) ^ 2 / h ^ 2) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c2 : ContinuousOn (fun h : ℝ => h ^ 2 / (sq096 h) + (sq096 h) - (1 : ℝ) / (sq096 h)) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c3 : ContinuousOn (fun h : ℝ => -(2 : ℝ) * h - (2 : ℝ) * (sq096 h) ^ 2 / h + (2 : ℝ) / h) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c4 : ContinuousOn (fun h : ℝ => (2 : ℝ) * h + (2 : ℝ) * (sq096 h) ^ 2 / h - (2 : ℝ) / h) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c5 : ContinuousOn (fun h : ℝ => h ^ 2 / (2 : ℝ) + (sq096 h) ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / (sq096 h) ^ 2 + (sq096 h) ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c6 : ContinuousOn (fun h : ℝ => -h ^ 2 / (sq096 h) - (sq096 h) + (1 : ℝ) / (sq096 h)) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c7 : ContinuousOn (fun h : ℝ => h / (sq096 h) + (sq096 h) / h - (1 : ℝ) / (h * (sq096 h))) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c8 : ContinuousOn (fun h : ℝ => -(1 : ℝ) + (sq096 h) ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c9 : ContinuousOn (fun h : ℝ => -h / (sq096 h) - (sq096 h) / h + (1 : ℝ) / (h * (sq096 h))) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c10 : ContinuousOn (fun h : ℝ => (1 : ℝ) - (sq096 h) ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c11 : ContinuousOn (fun h : ℝ => -h ^ 2 / (2 : ℝ) - (sq096 h) ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (2 : ℝ) * (sq096 h) ^ 2 / h ^ 2) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c12 : ContinuousOn (fun h : ℝ => -h ^ 3 / (sq096 h) ^ 3 - h / (sq096 h) + h / (sq096 h) ^ 3) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c13 : ContinuousOn (fun h : ℝ => -(2 : ℝ) * h) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c14 : ContinuousOn (fun h : ℝ => (2 : ℝ) * h) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c15 : ContinuousOn (fun h : ℝ => h ^ 2 / (2 : ℝ) + (sq096 h) ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (sq096 h) ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c16 : ContinuousOn (fun h : ℝ => -(4 : ℝ) * h ^ 2 + (1 : ℝ) + (sq096 h) ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c17 : ContinuousOn (fun h : ℝ => (2 : ℝ) * h ^ 3 / (sq096 h) - (2 : ℝ) * h * (sq096 h) - h / (sq096 h) + (sq096 h) / h - (1 : ℝ) / (h * (sq096 h))) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c18 : ContinuousOn (fun h : ℝ => (4 : ℝ) * h ^ 2 - (1 : ℝ) - (sq096 h) ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c19 : ContinuousOn (fun h : ℝ => -(2 : ℝ) * h ^ 3 / (sq096 h) + (2 : ℝ) * h * (sq096 h) + h / (sq096 h) - (sq096 h) / h + (1 : ℝ) / (h * (sq096 h))) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c20 : ContinuousOn (fun h : ℝ => h ^ 3 / (sq096 h) ^ 3 + h / (sq096 h) - h / (sq096 h) ^ 3) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c21 : ContinuousOn (fun h : ℝ => -h ^ 2 / (sq096 h) + (sq096 h) + (1 : ℝ) / (sq096 h) + (2 : ℝ) * (sq096 h) / h ^ 2) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c22 : ContinuousOn (fun h : ℝ => h ^ 2 / (sq096 h) - (sq096 h) - (1 : ℝ) / (sq096 h) - (2 : ℝ) * (sq096 h) / h ^ 2) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c23 : ContinuousOn (fun h : ℝ => -(4 : ℝ) * h ^ 2 + (3 : ℝ) - (sq096 h) ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c24 : ContinuousOn (fun h : ℝ => (4 : ℝ) * h ^ 2 - (3 : ℝ) + (sq096 h) ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c25 : ContinuousOn (fun h : ℝ => -(1 : ℝ) + (sq096 h) ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)
theorem c26 : ContinuousOn (fun h : ℝ => (1 : ℝ) - (sq096 h) ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2) (Set.Ioo (0:ℝ) 1) := by
  repeat' first
    | exact continuousOn_const
    | exact sq096_contOn102
    | exact continuousOn_id
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.neg
    | apply ContinuousOn.mul
    | apply ContinuousOn.pow
    | apply ContinuousOn.div₀
    | apply ContinuousOn.inv₀
  all_goals
    (intro x hx
     have hx0 : (0:ℝ) < x := hx.1
     have hx1 : x < 1 := hx.2
     have hs0 : (0:ℝ) < sq096 x := sq096_pos102 hx0 hx1
     first
     | exact ne_of_gt hx0
     | exact ne_of_gt hs0
     | exact ne_of_gt (pow_pos hx0 _)
     | exact ne_of_gt (pow_pos hs0 _)
     | exact ne_of_gt (mul_pos hx0 hs0)
     | norm_num)

end KWRShapesA102
