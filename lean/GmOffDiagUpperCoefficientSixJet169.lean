import UpperFactors169
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
namespace GmOffDiagUpperCoefficientSixJet169
open GmOffDiagRadialDenominator160 GmOffDiagDenominatorSixJet166
open GmOffDiagReciprocalSixJet1242

noncomputable def S : ℝ := 1 + ∑ m ∈ Finset.range 7, K m

theorem S_one : 1 ≤ S := by
  have h : 0 ≤ ∑ m ∈ Finset.range 7, K m :=
    Finset.sum_nonneg (fun m hm => K_nonneg m)
  unfold S
  linarith

theorem K_le_S (m : ℕ) (hm : m ≤ 6) : K m ≤ S := by
  have h : K m ≤ ∑ j ∈ Finset.range 7, K j :=
    Finset.single_le_sum (fun j hj => K_nonneg j) (Finset.mem_range.mpr (by omega))
  unfold S
  linarith

theorem u_bound (m : ℕ) (hm : m ≤ 6) (x : ℝ) :
    |iteratedDeriv m u x| ≤ (8:ℝ)^6 * u x := by
  rw [abs_u_jet]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) (Real.exp_pos _).le

theorem q_smooth (k a : ℕ) (ha : a=1 ∨ a=2) (x : ℝ) (hx : 1 ≤ x) :
    ContDiffAt ℝ k (q a) x := by
  have hr := reciprocal_smooth k a ha x hx
  rcases ha with rfl | rfl
  · have he : q 1 = fun y => u y * (d 1 y)⁻¹ := funext q_one_global
    rw [he]
    exact (u_smooth k x).mul hr
  · have he : q 2 = fun y => (u y * (1+t y)) * (d 2 y)⁻¹ := funext q_two_global
    rw [he]
    exact ((u_smooth k x).mul (h_smooth k x (by linarith))).mul hr

theorem upper_coefficient_sixjet169 :
    ∃ C : ℝ, 0 < C ∧
      ∀ a : ℕ, (a = 1 ∨ a = 2) →
        (∀ l : ℝ, 1 ≤ l →
          ContDiffAt ℝ 6 (GmOffDiagRadialDenominator160.q a) l) ∧
        ∀ m : ℕ, m ≤ 6 → ∀ l : ℝ, 1 ≤ l →
          |iteratedDeriv m (GmOffDiagRadialDenominator160.q a) l| ≤
            C * Real.exp (-8 * l) := by
  obtain ⟨B, hB, hb⟩ := reciprocal_sixjet1242
  have hS : 0 < S := lt_of_lt_of_le (by norm_num) S_one
  refine ⟨S*S*((8:ℝ)^6*181)*B, by positivity, ?_⟩
  intro a ha
  refine ⟨fun l hl => q_smooth 6 a ha l hl, ?_⟩
  intro m hm x hx
  have hxs := regularSet_member a ha x hx
  have hu (k : ℕ) : ContDiffOn ℝ k u (regularSet a) :=
    fun y hy => (u_smooth k y).contDiffWithinAt
  have hh (k : ℕ) : ContDiffOn ℝ k (fun y => 1+t y) (regularSet a) :=
    fun y hy => (h_smooth k y hy.1).contDiffWithinAt
  have hrB (k : ℕ) (hk : k ≤ m) : |iteratedDeriv k (fun y => (d a y)⁻¹) x| ≤ B := by
    apply ((hb a ha).2 k (hk.trans hm) x hx).trans
    exact div_le_self hB.le (one_le_pow₀ hx)
  have huB (k : ℕ) (hk : k ≤ m) := u_bound k (hk.trans hm) x
  have hhB (k : ℕ) (hk : k ≤ m) := h_bound k (hk.trans hm) x hx
  have hvB (k : ℕ) (hk : k ≤ m) :
      |iteratedDeriv k (fun y => u y * (1+t y)) x| ≤ S*((8:ℝ)^6*u x*181) := by
    have hp := product_bound (regularSet_open a) hu hh k x hxs
      ((8:ℝ)^6*u x) 181 (fun j hj => huB j (hj.trans hk))
      (fun j hj => hhB j (hj.trans hk))
    exact hp.trans (mul_le_mul_of_nonneg_right (K_le_S k (hk.trans hm)) (by unfold u; positivity))
  rcases ha with rfl | rfl
  · have he : q 1 = fun y => u y * (d 1 y)⁻¹ := funext q_one_global
    rw [he]
    have hp := product_bound (regularSet_open 1) hu (r_regular 1) m x hxs
      ((8:ℝ)^6*u x) B huB hrB
    have hfac : S ≤ S*S*181 := by nlinarith [S_one, sq_nonneg (S-1)]
    calc
      _ ≤ K m * (((8:ℝ)^6*u x)*B) := hp
      _ ≤ S * (((8:ℝ)^6*u x)*B) :=
        mul_le_mul_of_nonneg_right (K_le_S m hm) (by unfold u; positivity)
      _ ≤ (S*S*181) * (((8:ℝ)^6*u x)*B) :=
        mul_le_mul_of_nonneg_right hfac (by unfold u; positivity)
      _ = _ := by unfold u; ring
  · have he : q 2 = fun y => (u y * (1+t y)) * (d 2 y)⁻¹ := funext q_two_global
    rw [he]
    have hp := product_bound (regularSet_open 2) (fun k => (hu k).mul (hh k))
      (r_regular 2) m x hxs (S*((8:ℝ)^6*u x*181)) B hvB hrB
    calc
      _ ≤ K m * ((S*((8:ℝ)^6*u x*181))*B) := hp
      _ ≤ S * ((S*((8:ℝ)^6*u x*181))*B) :=
        mul_le_mul_of_nonneg_right (K_le_S m hm) (by unfold u; positivity)
      _ = _ := by unfold u; ring

end GmOffDiagUpperCoefficientSixJet169
