import GmOffDiagSym159
import GmProfileContinuity251
import Mathlib.Topology.Instances.Matrix
open GmOffDiagSym159 GmProfileContinuity251
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmKernelContinuity251

private theorem cast_cont {f : ℝ × ℝ → ℝ}
    (h : ContinuousOn f (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) :
    ContinuousOn (fun p => (f p : ℂ)) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
  Complex.continuous_ofReal.comp_continuousOn h

private theorem profile_cont (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ioi (0 : ℝ)))
    (n : Fin 3 → ℤ) (hn : n ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => f (lam n * p.1))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ∧
    ContinuousOn (fun p : ℝ × ℝ => f (lam n * p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  constructor
  · exact hf.comp (continuousOn_const.mul continuous_fst.continuousOn)
      (fun p hp => mul_pos (lam_pos251 n hn) hp.1)
  · exact hf.comp (continuousOn_const.mul continuous_snd.continuousOn)
      (fun p hp => mul_pos (lam_pos251 n hn) hp.2)

private theorem blk_cont (n : Fin 3 → ℤ) (a : ℕ)
    (f g h k : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hg : ContinuousOn g (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hh : ContinuousOn h (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hk : ContinuousOn k (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) :
    ContinuousOn (fun p => blk n a (f p) (g p) (h p) (k p))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  exact (((cast_cont hf).smul continuousOn_const |>.add
    ((cast_cont hg).smul continuousOn_const)).add
    ((cast_cont hh).smul continuousOn_const)).add
    ((cast_cont hk).smul continuousOn_const)

theorem blocks_continuousOn251 (n : Fin 3 → ℤ) (hn : n ≠ 0) (a : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => kPlusBlk n a p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ∧
    ContinuousOn (fun p : ℝ × ℝ => kMinusBlk n a p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  obtain ⟨rpY, rpS⟩ := profile_cont (Rp a) (Rp_continuousOn251 a) n hn
  obtain ⟨rmY, rmS⟩ := profile_cont (Rm a) (Rm_continuousOn251 a) n hn
  obtain ⟨vpY, vpS⟩ := profile_cont (Vp a) (Vp_continuousOn251 a) n hn
  obtain ⟨vmY, vmS⟩ := profile_cont (Vm a) (Vm_continuousOn251 a) n hn
  constructor
  · exact blk_cont n a _ _ _ _
      ((vpY.mul rmS).sub ((rpY.mul rmS).mul continuousOn_const))
      ((vpY.mul rpS).neg.add ((rpY.mul rpS).mul continuousOn_const))
      ((vmY.mul rmS).sub ((rmY.mul rmS).mul continuousOn_const))
      ((vmY.mul rpS).neg.add ((rmY.mul rpS).mul continuousOn_const))
  · exact blk_cont n a _ _ _ _
      ((rpY.mul vmS).sub ((rpY.mul rmS).mul continuousOn_const))
      ((rpY.mul vpS).neg.add ((rpY.mul rpS).mul continuousOn_const))
      ((rmY.mul vmS).sub ((rmY.mul rmS).mul continuousOn_const))
      ((rmY.mul vpS).neg.add ((rmY.mul rpS).mul continuousOn_const))

theorem kPlus_continuousOn251 (n : Fin 3 → ℤ) :
    ContinuousOn (fun p : ℝ × ℝ => kPlus n p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  by_cases hn : n = 0
  · subst n
    have hdiv : ContinuousOn (fun p : ℝ × ℝ => p.2 / p.1)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      continuous_snd.continuousOn.div continuous_fst.continuousOn
        (fun p hp => ne_of_gt hp.1)
    simpa only [kPlus, if_pos rfl] using
      ((cast_cont hdiv).smul (continuousOn_const (c := Ec (-1)))).add
        ((cast_cont (hdiv.pow 2)).smul (continuousOn_const (c := Ec (-2))))
  · simpa only [kPlus, if_neg hn] using
      ((blocks_continuousOn251 n hn 1).1.add (blocks_continuousOn251 n hn 2).1)

theorem kMinus_continuousOn251 (n : Fin 3 → ℤ) :
    ContinuousOn (fun p : ℝ × ℝ => kMinus n p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  by_cases hn : n = 0
  · subst n
    have hdiv : ContinuousOn (fun p : ℝ × ℝ => p.1 / p.2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      continuous_fst.continuousOn.div continuous_snd.continuousOn
        (fun p hp => ne_of_gt hp.2)
    simpa only [kMinus, if_pos rfl] using
      (((cast_cont hdiv).smul (continuousOn_const (c := Ec 1))).add
        ((cast_cont (hdiv.pow 2)).smul (continuousOn_const (c := Ec 2)))).neg
  · simpa only [kMinus, if_neg hn] using
      ((blocks_continuousOn251 n hn 1).2.add (blocks_continuousOn251 n hn 2).2)

theorem mult_continuousOn251 (i : Fin 5) (n : Fin 3 → ℤ) (K : ℝ × ℝ → M24)
    (hK : ContinuousOn K (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) :
    ContinuousOn (fun p : ℝ × ℝ => mult i (K p) n p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  unfold mult
  split_ifs
  · exact hK
  · exact (continuousOn_const.mul (cast_cont
      (continuous_fst.continuousOn.mul continuousOn_const))).smul hK
  · exact (continuousOn_const.mul (cast_cont
      (continuous_fst.continuousOn.mul continuousOn_const))).smul hK
  · exact (continuousOn_const.mul (cast_cont
      (continuous_fst.continuousOn.mul continuousOn_const))).smul hK
  · exact (continuousOn_const.add
      ((cast_cont continuous_fst.continuousOn).smul continuousOn_const)).mul hK

theorem mult_kPlus_continuousOn251 (i : Fin 5) (n : Fin 3 → ℤ) :
    ContinuousOn (fun p : ℝ × ℝ => mult i (kPlus n p.1 p.2) n p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  exact mult_continuousOn251 i n _ (kPlus_continuousOn251 n)

theorem mult_kMinus_continuousOn251 (i : Fin 5) (n : Fin 3 → ℤ) :
    ContinuousOn (fun p : ℝ × ℝ => mult i (kMinus n p.1 p.2) n p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  exact mult_continuousOn251 i n _ (kMinus_continuousOn251 n)
end GmKernelContinuity251
