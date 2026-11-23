import SegmentHelpers224
open scoped BigOperators
open GmOffDiagSym159 GmAffineEntrySumNorm1301 GmActualSegment224
set_option autoImplicit false
noncomputable section

namespace Input3SecondDifference

/-- The actual second frequency jet controls a two-step straight stencil. -/
theorem segment (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ), (a = 1 ∨ a = 2) →
      ∀ (y s : ℝ), c ≤ y → y ≤ 4-c → c ≤ s → s ≤ 4-c →
      ∀ (β : Bool), (if β then s ≤ y else y ≤ s) →
      ∀ (ξ : Fin 3 → ℝ) (j : Fin 3) (i : Fin 5) (h R : ℝ), 0 < h → 1 ≤ R →
      (∀ t ∈ Set.Icc 0 (2*h), R ≤ radius (shift ξ j t)) →
      N (Nat.iterate (fun g : ℝ → M24 => fun t => g (t+h)-g t) 2
        (rowCurve a y s β ξ j i) 0) ≤ C*h^2*R⁻¹*Real.exp (-(|y-s| *R)/2) := by
  obtain ⟨C,hC,sup⟩ := GmActualFiveRows211.actual_five_rows_sixjet211 c hc hc2
  refine ⟨576*C, by positivity, ?_⟩
  intro a ha y s hy hy' hs hs' β hb ξ j i h R hh hR guard
  let Q := rowCurve a y s β ξ j i
  let M := C*R⁻¹*Real.exp (-(|y-s| *R)/2)
  have hRp : 0 < R := by linarith
  have local_data (t : ℝ) (ht : t ∈ Set.Icc 0 (2*h)) :
      (∀ p q, ContDiffAt ℝ 6 (fun u => Q u p q) t) ∧
      (∀ p q, ‖iteratedDeriv 2 (fun u => Q u p q) t‖ ≤ M) := by
    let r := radius (shift ξ j t)
    have hRr : R ≤ r := guard t ht
    have hr : 0 < r := hRp.trans_le hRr
    have hd := sup a ha y s hy hy' hs hs' β hb (shift ξ j t) j (hR.trans hRr) i
    change (∀ p q, ContDiffAt ℝ 6 (fun u => rowCurve a y s β (shift ξ j t) j i u p q) 0) ∧
      (∀ m : ℕ, m ≤ 6 → N (J m (rowCurve a y s β (shift ξ j t) j i)) ≤
        C * (r*r⁻¹^m)*Real.exp (-(|y-s| *r)/2)) at hd
    rw [row_translate] at hd
    refine ⟨fun p q => smooth_unshift (fun u => Q u p q) t (hd.1 p q), ?_⟩
    intro p q
    have he := GmActualSegment224.entry_le (J 2 (fun u => Q (t+u))) p q
    have eq := congrFun (iteratedDeriv_comp_const_add 2 (fun v => Q v p q) t) 0
    change iteratedDeriv 2 (fun u => Q (t+u) p q) 0 = iteratedDeriv 2 (fun u => Q u p q) (t+0) at eq
    change ‖iteratedDeriv 2 (fun u => Q (t+u) p q) 0‖ ≤ _ at he
    rw [eq,add_zero] at he
    refine he.trans ((hd.2 2 (by omega)).trans ?_)
    rw [show r*r⁻¹^2 = r⁻¹ by field_simp; ring]
    apply mul_le_mul (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hr hRp).2 hRr) hC.le)
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hRr (abs_nonneg (y-s))]
  have he (p q : Fin 24) := GmDifferenceTower223.difference_bound223
    (fun r => iteratedDeriv r (fun u => Q u p q)) 2 0 h M hh (by dsimp [M]; positivity)
    (by intro r hr t ht; exact tower_deriv _ t ((local_data t (by simpa using ht)).1 p q) r (by omega))
    (by intro t ht; exact (local_data t (by simpa using ht)).2 p q)
  unfold N
  calc
    _ ≤ ∑ p : Fin 24, ∑ q : Fin 24, h^2*M := by
      apply Finset.sum_le_sum; intro p _
      apply Finset.sum_le_sum; intro q _
      rw [entry_difference]
      simpa only [iteratedDeriv_zero] using he p q
    _ = _ := by simp [M]; ring

end Input3SecondDifference
