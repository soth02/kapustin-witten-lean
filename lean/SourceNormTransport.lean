import FrameSourceTransport
import ActualSourceTransport

/-! Uniform sup-norm transfer from oriented frame source to physical source.
The bound is deliberately coarse; no source estimate or inverse is assumed. -/
noncomputable section
namespace KWSourceNormTransport
open KWStaticKWAlgebra KWFrameSourceTransport

private theorem three_bound (a b c : ℝ) (v w z : Vec) (M : ℝ)
    (ha : |a|≤2) (hb : |b|≤2) (hc : |c|≤2)
    (hv : ‖v‖≤M) (hw : ‖w‖≤M) (hz : ‖z‖≤M) :
    ‖a • v+b • w+c • z‖≤6*M := by
  have h (r : ℝ) (u : Vec) (hr : |r|≤2) (hu : ‖u‖≤M) : ‖r • u‖≤2*M := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hr hu (norm_nonneg _) (by norm_num)
  calc
    _≤‖a • v+b • w‖+‖c • z‖ := norm_add_le _ _
    _≤(‖a • v‖+‖b • w‖)+‖c • z‖ := add_le_add_right (norm_add_le _ _) _
    _≤6*M := by linarith [h a v ha hv,h b w hb hw,h c z hc hz]

private theorem minor_bound (Q : Rotation) (hQ : ∀i j, |Q i j|≤1)
    (i j a b : Fin 3) : |minor Q i j a b|≤2 := by
  have h (u v w z : Fin 3) : |Q u v*Q w z|≤1 := by
    rw [abs_mul]
    exact (mul_le_mul (hQ u v) (hQ w z) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  calc
    _≤|Q i a*Q j b|+|Q i b*Q j a| := abs_sub _ _
    _≤2 := by linarith [h i a j b,h i b j a]

/-- The row coordinates use a sup norm, hence the harmless factor six.
This does not identify spatial volume with frame rotation. -/
theorem rotate_source_bound (Q : Rotation) (hQ : ∀i j, |Q i j|≤1)
    (S : Fin 7 → Vec) : ‖rotateSource Q S‖≤6*‖S‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro row
  have ht (a b c : ℝ) (ha : |a|≤2) (hb : |b|≤2) (hc : |c|≤2)
      (i j k : Fin 7) : ‖a • S i+b • S j+c • S k‖≤6*‖S‖ :=
    three_bound a b c (S i) (S j) (S k) ‖S‖ ha hb hc
      (norm_le_pi_norm S i) (norm_le_pi_norm S j) (norm_le_pi_norm S k)
  have hq (i j : Fin 3) : |Q i j|≤2 := (hQ i j).trans (by norm_num)
  fin_cases row
  · exact ht _ _ _ (minor_bound Q hQ 0 1 0 1) (minor_bound Q hQ 0 1 0 2)
      (minor_bound Q hQ 0 1 1 2) 0 1 3
  · exact ht _ _ _ (minor_bound Q hQ 0 2 0 1) (minor_bound Q hQ 0 2 0 2)
      (minor_bound Q hQ 0 2 1 2) 0 1 3
  · exact ht _ _ _ (hq 0 0) (hq 0 1) (hq 0 2) 2 4 5
  · exact ht _ _ _ (minor_bound Q hQ 1 2 0 1) (minor_bound Q hQ 1 2 0 2)
      (minor_bound Q hQ 1 2 1 2) 0 1 3
  · exact ht _ _ _ (hq 1 0) (hq 1 1) (hq 1 2) 2 4 5
  · exact ht _ _ _ (hq 2 0) (hq 2 1) (hq 2 2) 2 4 5
  · exact (norm_le_pi_norm S 6).trans (by nlinarith [norm_nonneg S])

theorem orthogonal_entries (Q : Rotation) (ho : Q.transpose*Q=1) :
    ∀i j, |Q i j|≤1 := by
  intro i j
  have hsum : (∑k : Fin 3, (Q k j)^2)=1 := by
    have h:=congrFun (congrFun ho j) j
    simpa [Matrix.mul_apply,Matrix.transpose_apply,pow_two] using h
  have hi : (Q i j)^2≤1 := by
    rw [←hsum]
    exact Finset.single_le_sum (fun k _=>sq_nonneg (Q k j)) (Finset.mem_univ i)
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

end KWSourceNormTransport
