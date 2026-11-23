import GmOffDiagReciprocalSixJet1242
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ReciprocalInduction1242

/-- Weighted Leibniz estimate with independent offsets on the two factors.
This is weaker than the reciprocal target: it supplies no reciprocal bound. -/
theorem weighted_product {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ∀ k : ℕ, ContDiffOn ℝ k f s) (hg : ∀ k : ℕ, ContDiffOn ℝ k g s)
    (n p q : ℕ) (x : ℝ) (hxs : x ∈ s) (hx : 0 ≤ x) (A B : ℝ)
    (hA : ∀ k ≤ n, x^(k+p) * |iteratedDeriv k f x| ≤ A)
    (hB : ∀ k ≤ n, x^(k+q) * |iteratedDeriv k g x| ≤ B) :
    x^(n+(p+q)) * |iteratedDeriv n (fun y => f y * g y) x| ≤
      (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) * (A*B) := by
  have hu : UniqueDiffOn ℝ s := hs.uniqueDiffOn
  have hb := norm_iteratedFDerivWithin_mul_le (hf n) (hg n) hu hxs (n := n) le_rfl
  have hfx (k : ℕ) := (hf k).contDiffAt (hs.mem_nhds hxs)
  have hgx (k : ℕ) := (hg k).contDiffAt (hs.mem_nhds hxs)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu ((hfx n).mul (hgx n)) hxs,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hb
  have heF (k : ℕ) : ‖iteratedFDerivWithin ℝ k f s x‖ = |iteratedDeriv k f x| := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hfx k) hxs,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have heG (k : ℕ) : ‖iteratedFDerivWithin ℝ k g s x‖ = |iteratedDeriv k g x| := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hgx k) hxs,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  simp only [heF, heG] at hb
  calc
    _ ≤ x^(n+(p+q)) * (∑ i ∈ Finset.range (n+1),
        (n.choose i : ℝ) * |iteratedDeriv i f x| * |iteratedDeriv (n-i) g x|) :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg hx _)
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
      have hni : n-i ≤ n := Nat.sub_le _ _
      have hp : x^(n+(p+q)) = x^(i+p) * x^(n-i+q) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hp]
      have hprod := mul_le_mul (hA i hi') (hB (n-i) hni)
        (mul_nonneg (pow_nonneg hx _) (abs_nonneg _))
        ((mul_nonneg (pow_nonneg hx _) (abs_nonneg _)).trans (hA i hi'))
      calc
        _ = (n.choose i : ℝ) *
            ((x^(i+p) * |iteratedDeriv i f x|) *
             (x^(n-i+q) * |iteratedDeriv (n-i) g x|)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)

end ReciprocalInduction1242
