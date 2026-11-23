import Input3AxialFrequencyCutoff

open scoped BigOperators
open Set Input3FrequencyCutoff
set_option autoImplicit false
noncomputable section
namespace Input3FourierProduct

theorem cutoff_jets : ∃ K : ℝ, 1 ≤ K ∧ ∀ {L : ℝ}, 0 < L → ∀ (b t : ℝ) (m : ℕ), m ≤ 6 →
    |iteratedDeriv m (fun u => 1-scaled L (b+u)) t| ≤ K*L⁻¹^m := by
  choose B hB hjet using jet_bounded
  let K := 1 + ∑ k ∈ Finset.range 7, B k
  have hK : 1 ≤ K := by dsimp [K]; linarith [Finset.sum_nonneg (s:=Finset.range 7) (fun k _ => hB k)]
  refine ⟨K,hK,?_⟩
  intro L hL b t m hm
  rcases Nat.eq_zero_or_pos m with he|he
  · subst m; simp only [iteratedDeriv_zero,pow_zero,mul_one]
    have h1 : 0 ≤ scaled L (b+t) := bump.nonneg
    have h2 : scaled L (b+t) ≤ 1 := bump.le_one
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [iteratedDeriv_const_sub he]
    change |iteratedDeriv m (fun u => -scaled L (b+u)) t| ≤ _
    rw [iteratedDeriv_neg] 
    rw [abs_neg,iteratedDeriv_comp_const_add]
    unfold scaled
    rw [iteratedDeriv_comp_const_mul (bump.contDiff (n:=m)),abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hL.le) m),mul_comm K]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr hL.le) m)
    apply (hjet m _).trans
    have hh := Finset.single_le_sum (f:=B) (fun k _ => hB k) (Finset.mem_range.mpr (show m<7 by omega))
    dsimp only [K]; linarith

/-- Leibniz on the full stencil, with both endpoint derivatives computed in ℝ. -/
theorem six_product (a : ℝ → ℝ) (f : ℝ → ℂ)
    (ha : ∀ t ∈ Icc (0:ℝ) 6, ContDiffAt ℝ 6 a t)
    (hf : ∀ t ∈ Icc (0:ℝ) 6, ContDiffAt ℝ 6 f t)
    {P Q D : ℝ} (hP : 0 ≤ P) (hD : 0 ≤ D)
    (ea : ∀ t ∈ Icc (0:ℝ) 6, ∀ m : ℕ, m≤6 → |iteratedDeriv m a t| ≤ P*D^m)
    (ef : ∀ t ∈ Icc (0:ℝ) 6, ∀ m : ℕ, m≤6 → ‖iteratedDeriv m f t‖ ≤ Q*D^m) :
    ∀ t ∈ Icc (0:ℝ) 6, ‖iteratedDeriv 6 (fun u => a u • f u) t‖ ≤ 64*P*Q*D^6 := by
  intro t ht
  let S := Icc (0:ℝ) 6
  have hs : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (by norm_num)
  have hA : ContDiffOn ℝ 6 a S := fun x hx => (ha x hx).contDiffWithinAt
  have hF : ContDiffOn ℝ 6 f S := fun x hx => (hf x hx).contDiffWithinAt
  have hb := norm_iteratedFDerivWithin_smul_le hA hF hs ht (n:=6) (by norm_num)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs ((ha t ht).smul (hf t ht)) ht,norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hb
  apply hb.trans
  calc
    _ ≤ ∑ i ∈ Finset.range 7, ((6:ℕ).choose i:ℝ)*(P*Q*D^6) := by
      apply Finset.sum_le_sum
      intro i hi
      have hm : i≤6 := by simpa [Finset.mem_range,Nat.lt_succ_iff] using hi
      have hn : 6-i≤6 := Nat.sub_le .. 
      have hi' : (i:WithTop ℕ∞) ≤ 6 := by exact_mod_cast hm
      have hj' : ((6-i:ℕ):WithTop ℕ∞) ≤ 6 := by exact_mod_cast hn
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hs ((ha t ht).of_le hi') ht,
        iteratedFDerivWithin_eq_iteratedFDeriv hs ((hf t ht).of_le hj') ht,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv,norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
      have h := mul_le_mul (ea t ht i hm) (ef t ht (6-i) hn) (norm_nonneg _) (mul_nonneg hP (pow_nonneg hD _))
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine h.trans_eq ?_
      rw [show D^6 = D^i*D^(6-i) by rw [←pow_add]; congr 1; omega]
      ring
    _ = _ := by rw [← Finset.sum_mul]; norm_num [Finset.sum_range_succ,Nat.choose]; ring

end Input3FourierProduct
