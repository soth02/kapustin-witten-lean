import GmOffDiagSym159
open GmOffDiagSym159
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmProfileContinuity251

theorem Rp_continuousOn251 (a : ℕ) : ContinuousOn (Rp a) (Set.Ioi (0 : ℝ)) := by
  have hi : ContinuousOn (fun v : ℝ => v) (Set.Ioi (0 : ℝ)) := continuous_id.continuousOn
  have hs := Real.continuous_sinh.continuousOn (s := Set.Ioi (0 : ℝ))
  have hc := Real.continuous_cosh.continuousOn (s := Set.Ioi (0 : ℝ))
  have hq := hs.div hi (fun v hv => ne_of_gt hv)
  unfold Rp
  split_ifs
  · exact hs
  · exact hc.sub hq

theorem Rm_continuousOn251 (a : ℕ) : ContinuousOn (Rm a) (Set.Ioi (0 : ℝ)) := by
  have hi : ContinuousOn (fun v : ℝ => v) (Set.Ioi (0 : ℝ)) := continuous_id.continuousOn
  have hs := Real.continuous_sinh.continuousOn (s := Set.Ioi (0 : ℝ))
  have hc := Real.continuous_cosh.continuousOn (s := Set.Ioi (0 : ℝ))
  have hn : ∀ v ∈ Set.Ioi (0 : ℝ), v ≠ 0 := fun v hv => ne_of_gt hv
  unfold Rm
  split_ifs
  · exact hc.sub (hs.div hi hn)
  · exact
      (hs.sub ((continuousOn_const.mul hc).div hi hn)).add
        ((continuousOn_const.mul hs).div (hi.pow 2) (fun v hv => pow_ne_zero 2 (hn v hv)))

theorem Vp_continuousOn251 (a : ℕ) : ContinuousOn (Vp a) (Set.Ioi (0 : ℝ)) := by
  have hi : ContinuousOn (fun v : ℝ => v) (Set.Ioi (0 : ℝ)) := continuous_id.continuousOn
  have he : ContinuousOn (fun v : ℝ => Real.exp (-v)) (Set.Ioi (0 : ℝ)) :=
    Real.continuous_exp.comp continuous_id.neg |>.continuousOn
  unfold Vp
  split_ifs
  · exact he
  · exact
      (continuousOn_const.add (continuousOn_const.div hi (fun v hv => ne_of_gt hv))).mul he

theorem Vm_continuousOn251 (a : ℕ) : ContinuousOn (Vm a) (Set.Ioi (0 : ℝ)) := by
  have hi : ContinuousOn (fun v : ℝ => v) (Set.Ioi (0 : ℝ)) := continuous_id.continuousOn
  have hn : ∀ v ∈ Set.Ioi (0 : ℝ), v ≠ 0 := fun v hv => ne_of_gt hv
  have he : ContinuousOn (fun v : ℝ => Real.exp (-v)) (Set.Ioi (0 : ℝ)) :=
    Real.continuous_exp.comp continuous_id.neg |>.continuousOn
  unfold Vm
  split_ifs
  · exact
      (continuousOn_const.add (continuousOn_const.div hi hn)).neg.mul he
  · exact
      ((continuousOn_const.add (continuousOn_const.div hi hn)).add
        (continuousOn_const.div (hi.pow 2) (fun v hv => pow_ne_zero 2 (hn v hv)))).neg.mul he

theorem lam_pos251 (n : Fin 3 → ℤ) (hn : n ≠ 0) : 0 < lam n := by
  obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hn (funext h)
  have hx : xi n j ≠ 0 := mul_ne_zero
    (ne_of_gt (div_pos Real.pi_pos (by norm_num))) (by exact_mod_cast hj)
  apply Real.sqrt_pos.mpr
  exact lt_of_lt_of_le (sq_pos_iff.mpr hx)
    (Finset.single_le_sum (fun i _ => sq_nonneg (xi n i)) (Finset.mem_univ j))
end GmProfileContinuity251
