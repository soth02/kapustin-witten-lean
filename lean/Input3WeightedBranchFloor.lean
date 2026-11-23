import Input3AllPeriodBranchRatio
import Input3AllPeriodCorrectedUniqueness

open Set Filter GmOffDiagSym159 GmAffineEntrySumNorm1301 Input3SeparatedKernel Input3AllPeriod
open Input3OriginalProjectors (band)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3WeightedUniqueness

theorem branch_floor (k : ℕ) (n : Lattice) {y : ℝ} (hy : y∈band) :
    ∃ D : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i j, ‖branch true k n y s i j‖ ≤ D*s := by
  have h (z : M24) (i j : Fin 24) : ‖z i j‖ ≤ N z :=
    (Finset.single_le_sum (fun l _ => norm_nonneg (z i l)) (Finset.mem_univ j)).trans (row_le z i)
  have e : ∀ᶠ s : ℝ in 𝓝[>] 0, s∈Ioo 0 y := Ioo_mem_nhdsGT hy.1
  by_cases hn : n=0
  · subst n
    let Z := N (Ec (-1))+N (Ec (-2))
    refine ⟨Z/y,?_⟩
    filter_upwards [e] with s hs i j
    apply (h _ i j).trans
    simp only [branch,if_pos rfl,if_true,kPlus_zero]
    apply (N_add _ _).trans
    rw [N_smul,N_smul]
    let t := s/y
    have ht : 0≤t := div_nonneg hs.1.le hy.1.le
    have ht1 : t≤1 := (div_le_one hy.1).mpr hs.2.le
    have hs2 : t^2≤t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
    change ‖(t:ℂ)‖*N (Ec (-1))+‖((t^2:ℝ):ℂ)‖*N (Ec (-2)) ≤ Z/y*s
    rw [Complex.norm_real,Complex.norm_real, Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg (sq_nonneg _)]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right hs2 (N_nonneg _)) _).trans_eq (by dsimp [t,Z];ring)
  · obtain ⟨C,_,hc⟩ := nonzero_ratios k n hn
    refine ⟨C/y,?_⟩
    filter_upwards [e] with s hs i j
    exact ((h _ i j).trans (hc hs.1 hs.2.le hy.2.le).1).trans_eq (by ring)

end Input3WeightedUniqueness
