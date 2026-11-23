import Input3AxialFrequencyCutoff
import Input3AllPeriodSeparation
open Set Filter Input3AllPeriodSeparation
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3ContinuousWindow

def window (T : ℕ) (n : Label) : ℝ :=
  ∏ j : Fin 3, Input3FrequencyCutoff.scaled T (n j : ℝ)

private theorem finite_box (T : ℕ) : Set.Finite {n : Label | ∀ j, |n j|≤2*(T:ℤ)} := by
  let B := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(2*(T:ℤ))) (2*(T:ℤ)))
  apply B.finite_toSet.subset
  intro n hn
  exact Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr (abs_le.mp (hn j))

def box (T : ℕ) : Finset Label := (finite_box T).toFinset

theorem box_iff {T : ℕ} {n : Label} : n∈box T ↔ ∀ j, |n j|≤2*(T:ℤ) := Set.Finite.mem_toFinset _

theorem window_mem (T : ℕ) (n : Label) : 0≤window T n ∧ window T n≤1 := by
  refine ⟨Finset.prod_nonneg fun _ _ => Input3FrequencyCutoff.bump.nonneg,?_⟩
  exact Finset.prod_le_one (fun _ _ => Input3FrequencyCutoff.bump.nonneg) (fun _ _ => Input3FrequencyCutoff.bump.le_one)

theorem window_one {T : ℕ} (hT : 0<T) {n : Label} (hn : ∀ j, |(n j:ℝ)|≤T) : window T n=1 := by
  have ht : 0<(T:ℝ) := by exact_mod_cast hT
  apply Finset.prod_eq_one
  intro j _
  apply Input3FrequencyCutoff.flat_in
  rw [abs_mul,abs_of_pos (inv_pos.mpr ht)]
  exact (inv_mul_le_iff₀ ht).mpr (by simpa using hn j)

theorem window_zero {T : ℕ} (hT : 0<T) {n : Label} (hn : n∉box T) : window T n=0 := by
  classical
  have ht : 0<(T:ℝ) := by exact_mod_cast hT
  have hn' : ∃ j, ¬ |n j|≤2*(T:ℤ) := by
    by_contra! h
    exact hn (box_iff.mpr h)
  obtain ⟨j,hj⟩ := hn'
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  apply Input3FrequencyCutoff.flat_out
  rw [abs_mul,abs_of_pos (inv_pos.mpr ht)]
  apply (le_inv_mul_iff₀ ht).mpr
  have h : 2*(T:ℝ) ≤ |(n j:ℝ)| := by exact_mod_cast (le_of_lt (lt_of_not_ge hj))
  linarith

theorem eventually_full (n : Label) : ∀ᶠ T : ℕ in atTop, n∈box T ∧ window T n=1 := by
  let N := ∑ j : Fin 3, (n j).natAbs
  filter_upwards [eventually_ge_atTop (N+1)] with T hT
  have ht : 0<T := by omega
  have h (j : Fin 3) : (n j).natAbs≤T :=
    (Finset.single_le_sum (f:=fun j : Fin 3 => (n j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (by omega : N≤T)
  have hi (j : Fin 3) : |n j|≤(T:ℤ) := by
    rw [←Int.natCast_natAbs];exact_mod_cast (h j)
  exact ⟨box_iff.mpr (fun j => (hi j).trans (by omega)),window_one ht (fun j => by exact_mod_cast hi j)⟩

end Input3ContinuousWindow
