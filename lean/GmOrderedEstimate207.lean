import GmOrderedFamily207
open scoped BigOperators
open GmOffDiagSym159 GmAffineEntrySumNorm1301
set_option autoImplicit false
namespace GmActualOrderedBlock207
noncomputable def d (m : ℕ) : ℝ := (∏ h ∈ Finset.range m, (3*(h:ℝ)+5))*((m:ℝ)+1)
noncomputable def W (a : ℕ) : ℝ := ∑ i : Fin 8, N (weights a i)
theorem d_nonneg (m : ℕ) : 0 ≤ d m := by
  unfold d
  exact mul_nonneg (Finset.prod_nonneg (fun h _ => by positivity)) (by positivity)
theorem W_nonneg (a : ℕ) : 0 ≤ W a := Finset.sum_nonneg (fun i _ => N_nonneg _)

theorem block_estimate : ∀ c : ℝ, 0 < c → c < 2 → ∃ C : ℝ, 0 < C ∧
    ∀ a : ℕ, (a = 1 ∨ a = 2) → ∀ y s : ℝ,
    c ≤ y → y ≤ 4-c → c ≤ s → s ≤ 4-c →
    ∀ β : Bool, (if β then s ≤ y else y ≤ s) →
    ∀ ξ : Fin 3 → ℝ, ∀ j : Fin 3, 1 ≤ radius ξ →
    (∀ h k : Fin 24, ContDiffAt ℝ 6 (fun t => blockCurve a y s β ξ j t h k) 0) ∧
    ∀ m : ℕ, m ≤ 6 → N (J m (blockCurve a y s β ξ j)) ≤
      C * ((radius ξ)⁻¹)^m * Real.exp (-(|y-s| *radius ξ)/2) := by
  intro c hc hc2
  obtain ⟨Cs, hCs, sup⟩ := GmLiteralFiniteMatrix202.literal_finite_matrix_sixjet202 c hc hc2
  let D : ℝ := 1 + ∑ m ∈ Finset.range 7, d m
  let V : ℝ := 1 + W 1 + W 2
  have hD : 0 < D := by
    have hn : 0 ≤ ∑ m ∈ Finset.range 7, d m := Finset.sum_nonneg (fun m _ => d_nonneg m)
    dsimp [D]; linarith
  have hV : 0 < V := by dsimp [V]; linarith [W_nonneg 1, W_nonneg 2]
  refine ⟨D * Cs * V, mul_pos (mul_pos hD hCs) hV, ?_⟩
  intro a ha y s hy hy' hs hs' β hβ ξ j hr
  obtain ⟨hB, hx, heq⟩ := radial_guards ξ j hr
  obtain ⟨hqp, hu, hv⟩ := angular_guards ξ j
  have h := sup 8 (fun _ => a) (fun _ => ha)
    (fun i => tableF a β (slot i)) (fun i => tableG a β (slot i))
    (fun i => tableR a β (slot i))
    (fun i => tableF_mem a β (slot i)) (fun i => tableG_mem a β (slot i))
    (fun i => tableR_mem a β (slot i)) y s hy hy' hs hs' β hβ
    (fun i => tableSign (slot i)) (fun i => tableSign_mem (slot i))
    (fun i => profile a y s β (slot i)) (fun i => profile_global a y s β (slot i))
    degree (fun _ => 0) hqp (ξ j) (transverse ξ j) (radius ξ) hB hx heq hr
    (fun i => ξ (coord i)) (velocity j) (fun _ => 0) (fun _ => 0)
    hu (fun _ => by simpa using le_trans zero_le_one hr) hv (fun _ => by norm_num)
    (weights a)
  refine ⟨?_, ?_⟩
  · rw [entire_curve]
    exact h.1
  intro m hm
  have hd : d m ≤ D := by
    have hb := Finset.single_le_sum (fun k (_ : k ∈ Finset.range 7) => d_nonneg k)
      (show m ∈ Finset.range 7 by simp only [Finset.mem_range]; omega)
    dsimp [D]; linarith
  have hw : W a ≤ V := by
    rcases ha with rfl | rfl <;> dsimp [V] <;> linarith [W_nonneg 1, W_nonneg 2]
  have hfac : d m * Cs * W a ≤ D * Cs * V :=
    mul_le_mul (mul_le_mul_of_nonneg_right hd hCs.le) hw (W_nonneg a)
      (mul_pos hD hCs).le
  calc
    _ ≤ d m * Cs * ((radius ξ)⁻¹)^m * Real.exp (-(|y-s| *radius ξ)/2) * W a := by
      rw [entire_curve]
      exact h.2 m hm
    _ = (d m * Cs * W a) * (((radius ξ)⁻¹)^m * Real.exp (-(|y-s| *radius ξ)/2)) := by ring
    _ ≤ (D * Cs * V) * (((radius ξ)⁻¹)^m * Real.exp (-(|y-s| *radius ξ)/2)) :=
      mul_le_mul_of_nonneg_right hfac (mul_nonneg (pow_nonneg (inv_nonneg.mpr (le_trans zero_le_one hr)) _) (Real.exp_pos _).le)
    _ = _ := by ring
end GmActualOrderedBlock207
