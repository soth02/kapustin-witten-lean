import Input3LatticeShells

open scoped BigOperators
open Input3SeparatedKernel Input3LatticeShells
set_option autoImplicit false
noncomputable section
namespace Input3ScaledLattice

/-- An inverse-power tail on a moving radius has the correct three-dimensional scaling. -/
theorem reciprocal_step (a : ℕ) {t : ℝ} (ht : 0 < t) :
    (t+1)⁻¹^(a+2) ≤ t⁻¹^(a+1)-(t+1)⁻¹^(a+1) := by
  have h1 : 0 < t+1 := by linarith
  have hi : (t+1)⁻¹ ≤ t⁻¹ := (inv_le_inv₀ h1 ht).mpr (by linarith)
  have hs : (t+1)⁻¹^2 ≤ t⁻¹-(t+1)⁻¹ := by
    rw [show t⁻¹-(t+1)⁻¹ = t⁻¹*(t+1)⁻¹ by field_simp,pow_two]
    exact mul_le_mul_of_nonneg_right hi (inv_nonneg.mpr h1.le)
  have hp := pow_le_pow_left₀ (inv_nonneg.mpr h1.le) hi a
  have hm := mul_le_mul_of_nonneg_right hs (pow_nonneg (inv_nonneg.mpr h1.le) a)
  have hm' := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr ht.le)
  rw [pow_succ,pow_succ,pow_succ]
  nlinarith only [hm,hm']

theorem one_dimensional (a : ℕ) {L : ℝ} (hL : 0 < L) :
    let f := fun k : ℕ => (L+(k:ℝ)+1)⁻¹^(a+2)
    Summable f ∧ ∑' k, f k ≤ L⁻¹^(a+1) := by
  let f := fun k : ℕ => (L+(k:ℝ)+1)⁻¹^(a+2)
  let v := fun k : ℕ => (L+(k:ℝ))⁻¹^(a+1)
  have hf k : 0 ≤ f k := by dsimp [f]; positivity
  have step k : f k ≤ v k-v (k+1) := by
    simpa only [f,v,Nat.cast_add,Nat.cast_one,←add_assoc] using
      (reciprocal_step a (t:=L+(k:ℝ)) (by positivity))
  have hpartial (n : ℕ) : ∑ k ∈ Finset.range n, f k ≤ L⁻¹^(a+1) := by
    have h := Finset.sum_le_sum (s:=Finset.range n) (fun k _ => step k)
    exact le_trans h (by
      have e : (∑ k ∈ Finset.range n, (v k-v (k+1))) = v 0 - v n := by
        simpa only [Finset.sum_sub_distrib,neg_sub] using
          congrArg Neg.neg (Finset.sum_range_sub v n)
      rw [e]
      have hn : 0 ≤ v n := by dsimp [v]; positivity
      simpa only [v,Nat.cast_zero,add_zero] using (sub_le_self (v 0) hn))
  exact ⟨summable_of_sum_range_le hf hpartial,Real.tsum_le_of_sum_range_le hf hpartial⟩

theorem high_mass {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (a : ℕ) (f : Lattice → ℝ)
    (hf : ∀ n, 0 ≤ f n)
    (hd : ∀ n, f n ≤ C*(L+(shell n:ℝ)+1)⁻¹^(a+4)) :
    Summable f ∧ ∑' n, f n ≤ 8*C*L⁻¹^(a+1) := by
  let g := fun k : ℕ => C*(L+(k:ℝ)+1)⁻¹^(a+4)
  let u := fun k : ℕ => (L+(k:ℝ)+1)⁻¹^(a+2)
  obtain ⟨hs,hm⟩ := one_dimensional a hL
  have dom (k : ℕ) : 8*(1+(k:ℝ))^2*g k ≤ (8*C)*u k := by
    let x := L+(k:ℝ)+1
    have hx : 0 < x := by dsimp [x]; positivity
    have hx' : 1+(k:ℝ) ≤ x := by dsimp [x]; linarith
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(k:ℝ)) hx' 2
    change 8*(1+(k:ℝ))^2*(C*x⁻¹^(a+4)) ≤ (8*C)*x⁻¹^(a+2)
    calc
      _ ≤ 8*x^2*(C*x⁻¹^(a+4)) := by gcongr
      _ = _ := by rw [show a+4 = a+2+2 by omega,pow_add]; field_simp [hx.ne']; ring
  have nn (k : ℕ) : 0 ≤ 8*(1+(k:ℝ))^2*g k := by dsimp [g]; positivity
  have hS := hs.mul_left (8*C)
  have hG := Summable.of_nonneg_of_le nn dom hS
  obtain ⟨hF,hB⟩ := shell_sum f g hf (fun k => by dsimp [g]; positivity) hd hG
  refine ⟨hF,hB.trans ((hG.tsum_le_tsum dom hS).trans ?_)⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- A low box occupying shells 0,…,M has at most cubic mass. -/
theorem low_mass {C : ℝ} (hC : 0 ≤ C) (M : ℕ) (f : Lattice → ℝ)
    (hf : ∀ n, 0 ≤ f n) (hb : ∀ n, f n ≤ C) (hz : ∀ n, M < shell n → f n = 0) :
    Summable f ∧ ∑' n, f n ≤ 8*C*(M+1:ℝ)^3 := by
  let g := fun k : ℕ => if k ≤ M then C else 0
  let u := fun k : ℕ => 8*(1+(k:ℝ))^2*g k
  have hu {k : ℕ} (h : k ∉ Finset.range (M+1)) : u k = 0 := by
    have h' : ¬ k ≤ M := by simpa [Finset.mem_range,Nat.lt_succ_iff] using h
    simp [u,g,h']
  have hs : Summable u := summable_of_ne_finset_zero (fun _ => hu)
  obtain ⟨hF,hB⟩ := shell_sum f g hf (fun k => by simp [g]; split <;> positivity)
    (fun n => by by_cases h : shell n ≤ M
                 · simpa [g,h] using hb n
                 · simp [g,h,hz n (lt_of_not_ge h)]) hs
  refine ⟨hF,hB.trans ?_⟩
  change ∑' k, u k ≤ _
  rw [tsum_eq_sum (fun _ => hu)]
  calc
    _ ≤ ∑ _k ∈ Finset.range (M+1), 8*(1+(M:ℝ))^2*C := by
      apply Finset.sum_le_sum
      intro k hk
      have he : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [u,g,if_pos he]
      gcongr
    _ = _ := by simp; ring

end Input3ScaledLattice
