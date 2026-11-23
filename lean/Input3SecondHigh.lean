import Input3SecondSegment
import Input3UniformTestSeries
import Input3HRGuard
import GmLatticeSampleBinding244
import GmLatticeSegmentTransport244

open scoped BigOperators
open GmOffDiagSym159 GmOffDiagOverlap159 GmAffineEntrySumNorm1301 GmActualSegment224
open Input3SeparatedKernel Input3UniformModes Input3HRGuard
set_option autoImplicit false
noncomputable section

namespace Input3SecondDifference

set_option maxHeartbeats 1200000 in
theorem high (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
      c ≤ y → y ≤ 4-c → c ≤ s → s ≤ 4-c →
      ∀ n : Lattice, (∃ l, 12 < |(n l : ℝ)|) →
      N ((diff j)^[2] (coeff i y s) n) ≤
        C * (weight n)⁻¹ * Real.exp (-(|y-s| * lam n)/4) := by
  obtain ⟨C, hC, hseg⟩ := segment c hc hc2
  let h := Real.pi / 3
  have hh : 0 < h := by dsimp [h]; positivity
  refine ⟨2*C*h^2*(24/Real.pi), by positivity, ?_⟩
  intro i j y s hy hy' hs hs' n hn
  let β : Bool := decide (s ≤ y)
  have hb : (if β then s ≤ y else y ≤ s) := by
    by_cases hu : s ≤ y <;> simp [β,hu]
    linarith
  let Q := fun a : ℕ => rowCurve a y s β (xi n) j i
  let R := lam n / 2
  have hR : 1 ≤ R := by dsimp [R]; linarith [lam_large244 n hn,Real.pi_gt_three]
  have hRp : 0 < R := by linarith
  have hbound (a : ℕ) (ha : a=1 ∨ a=2) :
      N (Nat.iterate (fun g : ℝ → M24 => fun t => g (t+h)-g t) 2 (Q a) 0) ≤
      C*h^2*R⁻¹*Real.exp (-(|y-s| * R)/2) :=
    hseg a ha y s hy hy' hs hs' β hb _ j i h R hh hR (fun t ht =>
      segment_radius244 n hn j t ⟨ht.1, by have ht' : t ≤ 2*(Real.pi/3) := ht.2; linarith [Real.pi_pos]⟩)
  have samples (k : ℕ) (hk : k ≤ 6) :
      coeff i y s (n+k • ej j) = Q 1 ((k:ℝ)*h) + Q 2 ((k:ℝ)*h) :=
    GmLatticeSampleBinding244.lattice_sample_binding244 y s (n+k • ej j)
      (sample_ne_zero244 n hn j k hk) _ (xi_shift244 n j k) i
  have tr := GmLatticeSegmentTransport244.iterate_diff_samples244
    j (coeff i y s) (fun t => Q 1 t + Q 2 t) n h samples 2 0 (by decide)
  simp only [zero_smul,add_zero,Nat.cast_zero,zero_mul] at tr
  rw [tr,GmLatticeSegmentTransport244.iterate_segment_add244]
  apply (N_add _ _).trans
  apply (add_le_add (hbound 1 (Or.inl rfl)) (hbound 2 (Or.inr rfl))).trans
  have hn0 : n ≠ 0 := by simpa using sample_ne_zero244 n hn j 0 (by decide)
  have hw : weight n ≤ (24/Real.pi)*R := by
    dsimp [R]
    convert weight_le_lam244 n hn0 using 1
    ring
  have hi : R⁻¹ ≤ (24/Real.pi)*(weight n)⁻¹ := by
    simpa only [one_mul,one_div,div_eq_mul_inv] using
      ((div_le_div_iff₀ hRp (weight_pos n)).mpr (by simpa using hw) :
        1/R ≤ (24/Real.pi)/weight n)
  rw [show -(|y-s| * R)/2 = -(|y-s| * lam n)/4 by dsimp [R]; ring]
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ 2*C*h^2)) (Real.exp_pos (-(|y-s| * lam n)/4)).le]

end Input3SecondDifference
