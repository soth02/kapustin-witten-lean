import Input3UniformTestSeries

open scoped BigOperators
open Input3SeparatedKernel Input3UniformModes
set_option autoImplicit false
noncomputable section
namespace Input3LatticeShells

noncomputable def shell (n : Lattice) : ℕ := ∑ j, (n j).natAbs

theorem shell_real (n : Lattice) : (shell n : ℝ) = ∑ j, |(n j : ℝ)| := by
  simp only [shell,Nat.cast_sum,Int.cast_natAbs,Int.cast_abs]

theorem weight_eq (n : Lattice) : weight n = 1 + (shell n : ℝ) := by
  rw [shell_real]; rfl

abbrev Slots (k : ℕ) := (Fin (k+1) × Fin (k+1)) × (Fin 3 → Bool)

/-- On shell k, two unsigned coordinates and three signs determine the third coordinate. -/
noncomputable def encode (n : Lattice) : (k : ℕ) × Slots k :=
  let h (i : Fin 3) : (n i).natAbs < shell n + 1 := Nat.lt_succ_of_le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (n j).natAbs) (Finset.mem_univ i))
  ⟨shell n, (⟨(n 0).natAbs,h 0⟩,⟨(n 1).natAbs,h 1⟩),fun i => decide (0 ≤ n i)⟩

private theorem signed_unique {z w : ℤ} (ha : z.natAbs = w.natAbs)
    (hs : decide (0 ≤ z) = decide (0 ≤ w)) : z = w := by
  rcases Int.natAbs_eq_natAbs_iff.mp ha with h|h
  · exact h
  · by_cases hz : 0 ≤ z <;> by_cases hw : 0 ≤ w <;> simp_all <;> omega

theorem encode_injective : Function.Injective encode := by
  intro n m h
  have h0 : (n 0).natAbs = (m 0).natAbs := congrArg (fun (p : (k : ℕ) × Slots k) => p.2.1.1.val) h
  have h1 : (n 1).natAbs = (m 1).natAbs := congrArg (fun (p : (k : ℕ) × Slots k) => p.2.1.2.val) h
  have hS : shell n = shell m := congrArg Sigma.fst h
  simp only [shell,Fin.sum_univ_three] at hS
  have h2 : (n 2).natAbs = (m 2).natAbs := by omega
  funext j
  apply signed_unique _ (congrArg (fun (p : (k : ℕ) × Slots k) => p.2.2 j) h)
  fin_cases j <;> assumption

set_option maxHeartbeats 800000 in
theorem shell_sum (f : Lattice → ℝ) (g : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hg : ∀ k, 0 ≤ g k) (h : ∀ n, f n ≤ g (shell n))
    (hs : Summable (fun k : ℕ => 8*(1+(k:ℝ))^2*g k)) :
    Summable f ∧ ∑' n, f n ≤ ∑' k : ℕ, 8*(1+(k:ℝ))^2*g k := by
  let F := fun p : (k : ℕ) × Slots k => g p.1
  have hslots (k : ℕ) : ∑' t : Slots k, F ⟨k,t⟩ = 8*(1+(k:ℝ))^2*g k := by
    simp [F,Slots,Fintype.card_pi]
    left
    ring
  have hF : Summable F := (summable_sigma_of_nonneg (fun p => hg p.1)).2
    ⟨fun _ => (hasSum_fintype _).summable,hs.congr (fun k => (hslots k).symm)⟩
  have hc : Summable (fun n => F (encode n)) := hF.comp_injective encode_injective
  have hfs : Summable f := Summable.of_nonneg_of_le hf h hc
  refine ⟨hfs,?_⟩
  calc
    _ ≤ ∑' p, F p := hfs.tsum_le_tsum_of_inj encode encode_injective (fun p _ => hg p.1) h hF
    _ = _ := by rw [hF.tsum_sigma]; simp only [hslots]

end Input3LatticeShells
