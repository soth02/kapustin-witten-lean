import GmOffDiagonalValues215
import GmVertical252
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
open scoped BigOperators
open GmOffDiagSym159 GmOffDiagOverlap159
set_option autoImplicit false
namespace GmSepAgree264
theorem sep_agree264 (i : Fin 5) :
    let a : ℝ × ℝ → (Fin 3 → ℤ) → M24 := fun p m =>
      mult i (if p.2 ≤ p.1 then kPlus m p.1 p.2 else kMinus m p.1 p.2) m p.1
    let Q : Fin 3 → ℝ × ℝ → (Fin 3 → ℝ) → M24 := fun k p r =>
      (dj k r ^ 6)⁻¹ • F216 (Nat.iterate (diff k) 6 (a p)) r
    let G : (ℝ × ℝ) × (Fin 3 → ℝ) → M24 := fun q =>
      if dj 0 q.2 ≠ 0 then Q 0 q.1 q.2
      else if dj 1 q.2 ≠ 0 then Q 1 q.1 q.2
      else if dj 2 q.2 ≠ 0 then Q 2 q.1 q.2
      else F216 (a q.1) q.2
    ∀ q ∈ ({p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 4 ∧ 0 < p.2 ∧ p.2 < 4 ∧ p.1 ≠ p.2} ×ˢ
        (Set.univ : Set (Fin 3 → ℝ))), G q = F216 (a q.1) q.2 := by
  intro a Q G q hq
  obtain ⟨⟨hy, hy4, hs, hs4, hne⟩, _⟩ := hq
  let d : ℝ := min (min q.1.1 (4 - q.1.1)) (min q.1.2 (4 - q.1.2))
  have hd : 0 < d := lt_min (lt_min hy (by linarith)) (lt_min hs (by linarith))
  have hdy : d ≤ q.1.1 := (min_le_left _ _).trans (min_le_left _ _)
  have hdy4 : d ≤ 4 - q.1.1 := (min_le_left _ _).trans (min_le_right _ _)
  have hds : d ≤ q.1.2 := (min_le_right _ _).trans (min_le_left _ _)
  have hds4 : d ≤ 4 - q.1.2 := (min_le_right _ _).trans (min_le_right _ _)
  have hc : 0 < d / 2 := by linarith
  have hc2 : d / 2 < 2 := by linarith
  have hh : 0 < |q.1.1 - q.1.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨D, κ, _hD, hκ, hB⟩ :=
    GmOffDiagonalValues215.all_lattice_offdiag_rows215 (d / 2) _ hc hc2 hh
  have hN (n : Fin 3 → ℤ) : GmAffineEntrySumNorm1301.N (a q.1 n) ≤
      D * Real.exp (-κ * ∑ l : Fin 3, |(n l : ℝ)|) :=
    (hB i q.1.1 q.1.2 (by linarith) (by linarith) (by linarith)
      (by linarith) le_rfl n).1
  have entry (X : M24) (k l : Fin 24) : ‖X k l‖ ≤ GmAffineEntrySumNorm1301.N X := by
    apply le_trans (Finset.single_le_sum (fun j _ => norm_nonneg (X k j)) (Finset.mem_univ l))
    exact Finset.single_le_sum
      (fun j _ => Finset.sum_nonneg (fun t _ => norm_nonneg (X j t))) (Finset.mem_univ k)
  have hv := (GmVertical252.exp_weight_summable252 κ hκ).mul_left D
  have hsum : Summable (fun n => ephase q.2 n • a q.1 n) := by
    apply Pi.summable.mpr
    intro k
    apply Pi.summable.mpr
    intro l
    refine Summable.of_norm_bounded _ hv (fun n => ?_)
    have hphase : ‖ephase q.2 n‖ = 1 := by
      exact Complex.norm_exp_ofReal_mul_I _
    change ‖ephase q.2 n * a q.1 n k l‖ ≤ _
    rw [norm_mul, hphase, one_mul]
    exact (entry _ k l).trans (hN n)
  have key (k : Fin 3) (hk : dj k q.2 ≠ 0) : Q k q.1 q.2 = F216 (a q.1) q.2 := by
    change (dj k q.2 ^ 6)⁻¹ • F216 (Nat.iterate (diff k) 6 (a q.1)) q.2 = _
    rw [(iter_step159 k q.2 6 (a q.1) hsum).2]
    exact inv_smul_smul₀ (pow_ne_zero 6 hk) _
  change (if dj 0 q.2 ≠ 0 then Q 0 q.1 q.2 else if dj 1 q.2 ≠ 0 then Q 1 q.1 q.2
    else if dj 2 q.2 ≠ 0 then Q 2 q.1 q.2 else F216 (a q.1) q.2) = _
  split_ifs with h0 h1 h2
  · exact key 0 h0
  · exact key 1 h1
  · exact key 2 h2
  · rfl
end GmSepAgree264
