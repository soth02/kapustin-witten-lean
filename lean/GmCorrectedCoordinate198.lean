import GmCorrectedRadial196
import GmCoordinateSixJetBound190
open scoped BigOperators
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmCorrectedCoordinate198
theorem signed_corrected_coordinate_sixjet198 :
    ∀ c : ℝ, 0 < c → c < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ a : ℕ, (a = 1 ∨ a = 2) →
      ∀ F G R : ℝ → ℝ,
        (F = GmOffDiagSym159.Rp a ∨ F = GmOffDiagSym159.Rm a) →
        (G = GmOffDiagSym159.Vp a ∨ G = GmOffDiagSym159.Vm a) →
        (R = GmOffDiagSym159.Rp a ∨ R = GmOffDiagSym159.Rm a) →
      ∀ y s : ℝ, c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
      ∀ β : Bool, (if β then s ≤ y else y ≤ s) →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ f : ℝ → ℝ,
        f = (fun t : ℝ => σ * (if β then
          G (t * y) * F (t * s) -
            R (t * y) * F (t * s) * GmOffDiagSym159.qa a t
        else
          F (t * y) * G (t * s) -
            F (t * y) * R (t * s) * GmOffDiagSym159.qa a t)) →
      ∀ q p m : ℕ, q + p ≤ 2 → m ≤ 6 →
      ∀ x B u v w z r : ℝ,
        0 ≤ B → 0 < x ^ 2 + B →
        r = Real.sqrt (x ^ 2 + B) → 1 ≤ r →
        |u| ≤ r → |w| ≤ r → |v| ≤ 1 → |z| ≤ 1 →
        |iteratedDeriv m
          (fun t : ℝ =>
            f (Real.sqrt ((x + t) ^ 2 + B)) *
              ((u + v * t) / Real.sqrt ((x + t) ^ 2 + B)) ^ q *
              ((w + z * t) / Real.sqrt ((x + t) ^ 2 + B)) ^ p) 0| ≤
          (∏ j ∈ Finset.range m, (3 * (j : ℝ) + 5)) *
            ((m : ℝ) + 1) * C * (r⁻¹)^m *
              Real.exp (-(|y - s| * r) / 2) := by
  intro c hc hc2
  obtain ⟨C, hC, hrad⟩ := GmCorrectedRadial196.signed_corrected_radial_sixjet196 c hc hc2
  refine ⟨C, hC, ?_⟩
  intro a ha F G R hF hG hR y s hy hy' hs hs' β hβ σ hσ f hf
  have hh := hrad a ha F G R hF hG hR y s hy hy' hs hs' β hβ σ hσ f hf
  intro q p m hqp hm x B u v w z r hB hx hr hr1 hu hw hv hz
  have rp : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have ht := GmCoordinateSixJetBound190.coordinate_sixjet_bound190
    q p m hqp hm x B u v w z r hB hx hr hu hw hv hz f (hh.1 r hr1)
  have jets : (∑ k ∈ Finset.range (m+1), |iteratedDeriv k f r| / r^(m-k)) ≤
      ((m:ℝ)+1) * (C * (r⁻¹)^m * Real.exp (-(|y-s| *r)/2)) := by
    calc
      _ ≤ ∑ k ∈ Finset.range (m+1), C * (r⁻¹)^m * Real.exp (-(|y-s| *r)/2) := by
        apply Finset.sum_le_sum
        intro k hk
        have km : k ≤ m := by have := Finset.mem_range.mp hk; omega
        have cancel : (r⁻¹)^k / r^(m-k) = (r⁻¹)^m := by
          rw [inv_pow, inv_pow, ← one_div (r^k), ← one_div (r^m)]
          rw [div_div, ← pow_add, Nat.add_sub_of_le km]
        calc
          _ ≤ (C * (r⁻¹)^k * Real.exp (-(|y-s| *r)/2)) / r^(m-k) :=
            div_le_div_of_nonneg_right (hh.2 k (km.trans hm) r hr1) (pow_nonneg rp.le _)
          _ = C * ((r⁻¹)^k / r^(m-k)) * Real.exp (-(|y-s| *r)/2) := by ring
          _ = _ := by rw [cancel]
      _ = _ := by simp [Finset.sum_const, Nat.cast_add, Nat.cast_one]
  have hp : 0 ≤ ∏ j ∈ Finset.range m, (3 * (j:ℝ) + 5) := by
    apply Finset.prod_nonneg
    intro j _
    positivity
  exact ht.trans ((mul_le_mul_of_nonneg_left jets hp).trans_eq (by ring))

end GmCorrectedCoordinate198
