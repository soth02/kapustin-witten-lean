import GmOffDiagSym159
import UpperFactors169
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
namespace GmOffDiagGrowingColumnSixJet172
open GmOffDiagDenominatorSixJet166 GmOffDiagUpperCoefficientSixJet169
open GmOffDiagReciprocalSixJet1242

-- The exponent index is 0 for reciprocal factors and 1 for growing factors.
def Envelope (c w : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧
    (∀ y, c ≤ y → y ≤ 4-c → ∀ n : ℕ, ∀ x : ℝ, 0 < x →
      ContDiffAt ℝ n (f y) x) ∧
    ∀ y, c ≤ y → y ≤ 4-c → ∀ m : ℕ, m ≤ 6 → ∀ x : ℝ, 1 ≤ x →
      |iteratedDeriv m (f y) x| ≤ A * Real.exp (w*(x*y))

theorem envelope_scale {c w : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Envelope c w f) (b : ℝ) : Envelope c w (fun y x => b*f y x) := by
  obtain ⟨A,hA,hs,hb⟩ := hf
  refine ⟨(|b|+1)*A, by positivity, ?_, ?_⟩
  · intro y hy hy' n x hx
    exact contDiffAt_const.mul (hs y hy hy' n x hx)
  · intro y hy hy' m hm x hx
    rw [iteratedDeriv_const_mul (hs y hy hy' m x (by linarith)), abs_mul]
    calc
      _ ≤ |b| * (A*Real.exp (w*(x*y))) := mul_le_mul_of_nonneg_left (hb y hy hy' m hm x hx) (abs_nonneg b)
      _ ≤ _ := by nlinarith [Real.exp_pos (w*(x*y))]

theorem envelope_add {c w : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : Envelope c w f) (hg : Envelope c w g) :
    Envelope c w (fun y x => f y x + g y x) := by
  obtain ⟨A,hA,hs,hb⟩ := hf
  obtain ⟨B,hB,ht,hb'⟩ := hg
  refine ⟨A+B, by positivity, ?_, ?_⟩
  · intro y hy hy' n x hx
    exact (hs y hy hy' n x hx).add (ht y hy hy' n x hx)
  · intro y hy hy' m hm x hx
    change |iteratedDeriv m (f y + g y) x| ≤ _
    rw [iteratedDeriv_add (hs y hy hy' m x (by linarith)) (ht y hy hy' m x (by linarith))]
    exact (abs_add _ _).trans (by nlinarith [hb y hy hy' m hm x hx, hb' y hy hy' m hm x hx])

theorem K_bound (m : ℕ) (hm : m ≤ 6) : K m ≤ 128 := by
  have hc : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [K, Finset.sum_range_succ, Nat.choose]

theorem envelope_mul {c v w : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : Envelope c v f) (hg : Envelope c w g) :
    Envelope c (v+w) (fun y x => f y x * g y x) := by
  obtain ⟨A,hA,hs,hb⟩ := hf
  obtain ⟨B,hB,ht,hb'⟩ := hg
  refine ⟨128*(A*B), by positivity, ?_, ?_⟩
  · intro y hy hy' n x hx
    exact (hs y hy hy' n x hx).mul (ht y hy hy' n x hx)
  · intro y hy hy' m hm x hx
    have hp := product_bound isOpen_Ioi
      (fun n z hz => (hs y hy hy' n z hz).contDiffWithinAt)
      (fun n z hz => (ht y hy hy' n z hz).contDiffWithinAt)
      m x (by change 0 < x; linarith)
      (A*Real.exp (v*(x*y))) (B*Real.exp (w*(x*y)))
      (fun k hk => hb y hy hy' k (hk.trans hm) x hx)
      (fun k hk => hb' y hy hy' k (hk.trans hm) x hx)
    apply hp.trans
    calc
      _ ≤ 128*((A*Real.exp (v*(x*y)))*(B*Real.exp (w*(x*y)))) :=
        mul_le_mul_of_nonneg_right (K_bound m hm) (by positivity)
      _ = _ := by rw [add_mul, Real.exp_add]; ring

theorem envelope_exp (c : ℝ) (hc : 0 < c) (s : ℝ) (hs : s=1 ∨ s= -1) :
    Envelope c 1 (fun y x => Real.exp ((s*y)*x)) := by
  refine ⟨4097, by norm_num, ?_, ?_⟩
  · intro y hy hy' n x hx
    exact (contDiffAt_const.mul contDiffAt_id).exp
  · intro y hy hy' m hm x hx
    change |iteratedDeriv m (fun x => Real.exp ((s*y)*x)) x| ≤ _
    rw [congrFun (iteratedDeriv_exp_const_mul m (s*y)) x, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _)]
    have hy0 : 0 ≤ y := by linarith
    have hy4 : y ≤ 4 := by linarith
    have hsy : |s*y| ≤ 4 := by rcases hs with rfl|rfl <;> simp [abs_of_nonneg hy0] <;> linarith
    have hp : |s*y|^m ≤ (4096:ℝ) := by
      have hm' : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 := by omega
      have hp' := pow_le_pow_left₀ (abs_nonneg (s*y)) hsy m
      rcases hm' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hp' ⊢ <;> linarith
    have he : Real.exp (s*y*x) ≤ Real.exp (1*(x*y)) := by
      apply Real.exp_le_exp.mpr
      rcases hs with rfl|rfl <;> nlinarith
    exact (mul_le_mul hp he (Real.exp_pos _).le (by norm_num)).trans (by nlinarith [Real.exp_pos (1*(x*y))])

end GmOffDiagGrowingColumnSixJet172
