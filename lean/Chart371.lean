import NormFields371

noncomputable section
set_option autoImplicit false
namespace KWXNorm371
open Set Filter
open scoped Topology
open KWTargetPerturbation KWFprime255

noncomputable def T (x : Xprime) : Point → St := KWHmu396.Tq 0 0 x.val
noncomputable def Nx (x : Xprime) : ℝ := N (T x) + ∑ i : Fin 4, N (RhoD (T x) i)

theorem T_zero : T 0 = 0 := by simp only [T, KWXprimeU1.Xprime_zero_val, map_zero]
theorem T_add (x y : Xprime) : T (x + y) = T x + T y := by
  simp only [T, KWXprimeU1.Xprime_add_val, map_add]
theorem T_smul (c : ℝ) (x : Xprime) : T (c • x) = c • T x := by
  simp only [T, KWXprimeU1.Xprime_smul_val, map_smul]

theorem T_C1 (x : Xprime) : ContDiffOn ℝ 1 (T x) Q := by
  obtain ⟨u, hu, -, he, -, -⟩ := x.property
  exact (hu.mono KWXprimeU1.Q_sub_slab).congr he.symm

theorem T_differentiableAt (x : Xprime) {p : Point} (hp : p ∈ Q) :
    DifferentiableAt ℝ (T x) p :=
  (((T_C1 x).differentiableOn le_rfl) p hp).differentiableAt
    ((KWL0321.Q0box_open 0).mem_nhds hp)

theorem RhoD_T_add (x y : Xprime) (i : Fin 4) :
    EqOn (RhoD (T x + T y) i) (RhoD (T x) i + RhoD (T y) i) Q := by
  intro p hp
  have he := ((T_differentiableAt x hp).hasFDerivAt.add
    (T_differentiableAt y hp).hasFDerivAt).fderiv
  change p 3 • fderiv ℝ (fun z => T x z + T y z) p _ = _
  rw [he]
  simp only [ContinuousLinearMap.add_apply, Pi.add_apply, KWXprimeU1.RhoD, smul_add]

theorem RhoD_T_smul (c : ℝ) (x : Xprime) (i : Fin 4) :
    EqOn (RhoD (c • T x) i) (c • RhoD (T x) i) Q := by
  intro p hp
  have he := ((T_differentiableAt x hp).hasFDerivAt.const_smul c).fderiv
  change p 3 • fderiv ℝ (fun z => c • T x z) p _ = _
  rw [he]
  simp only [ContinuousLinearMap.smul_apply, Pi.smul_apply, KWXprimeU1.RhoD]
  exact smul_comm _ _ _

theorem Nx_nonneg (x : Xprime) : 0 ≤ Nx x := by
  obtain ⟨C, hC, hv, hd⟩ := chart_bounds x
  exact add_nonneg (N_nonneg hC hv) (Finset.sum_nonneg (fun i _ => N_nonneg hC (hd i)))

theorem Nx_zero : Nx 0 = 0 := by
  simp only [Nx, T_zero, KWXprimeU1.RhoD_zero, N_zero, Finset.sum_const_zero, add_zero]

theorem Nx_add_le (x y : Xprime) : Nx (x + y) ≤ Nx x + Nx y := by
  obtain ⟨C, hC, hx, hdx⟩ := chart_bounds x
  obtain ⟨D, hD, hy, hdy⟩ := chart_bounds y
  have hd : (∑ i : Fin 4, N (RhoD (T x + T y) i)) ≤
      (∑ i : Fin 4, N (RhoD (T x) i)) + ∑ i : Fin 4, N (RhoD (T y) i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [N_congr (RhoD_T_add x y i)]
    exact N_add_le hC hD (hdx i) (hdy i)
  have hv : N (T x + T y) ≤ N (T x) + N (T y) := N_add_le hC hD hx hy
  simp only [Nx, T_add]
  linarith

theorem Nx_smul (c : ℝ) (x : Xprime) : Nx (c • x) = |c| * Nx x := by
  obtain ⟨C, hC, hv, hd⟩ := chart_bounds x
  have hj : ∀ i : Fin 4, N (RhoD (c • T x) i) = |c| * N (RhoD (T x) i) := by
    intro i
    rw [N_congr (RhoD_T_smul c x i)]
    exact N_smul c hC (hd i)
  have hv' : N (c • T x) = |c| * N (T x) := N_smul c hC hv
  simp only [Nx, T_smul, hv', hj, Finset.mul_sum, mul_add]

theorem Nx_eq_zero (x : Xprime) (h : Nx x = 0) : x = 0 := by
  obtain ⟨C, hC, hv, hd⟩ := chart_bounds x
  have hsum : 0 ≤ ∑ i : Fin 4, N (RhoD (T x) i) :=
    Finset.sum_nonneg (fun i _ => N_nonneg hC (hd i))
  have hH : 0 ≤ H (T x) := H_nonneg (HSet_bdd hC hv)
  have hV : V (T x) ≤ 0 := by
    change V (T x) + H (T x) + _ = 0 at h
    linarith
  have hchart : ∀ p ∈ Q, KWHmu396.Tq 0 0 x.val p = 0 := by
    intro p hp
    exact norm_le_zero_iff.mp ((value_le_V (VSet_bdd hC hv) hp).trans hV)
  exact Subtype.ext (quotient_zero_of_chart x.val hchart)

theorem witness_independence (x : Xprime) (u : Point → St) (he : EqOn u (T x) Q) :
    Nx x = N u + ∑ i : Fin 4, N (RhoD u i) := by
  unfold Nx
  rw [N_congr he]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (N_congr (RhoD_congr he i)).symm

end KWXNorm371
