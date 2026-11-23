import Input3PhysicalInteriorGreen
open Set MeasureTheory GmOffDiagSym159 GmAffineEntrySumNorm1301
open Input3AllPeriod (branch)
open Input3AllPeriodSeparation (Label)
open Input3OriginalProjectors (band)
open Input3SeparatedKernel
set_option autoImplicit false
noncomputable section
namespace Input3ForcedFlux

theorem lower_bound (k : ℕ) (n : Label) : ∃ C : ℝ, 0≤C ∧
    ∀ {y s : ℝ}, y∈band → s∈Ioo 0 y → N (branch true k n y s)≤C := by
  by_cases hn : n=0
  · subst n
    refine ⟨N (Ec (-1))+N (Ec (-2)), add_nonneg (N_nonneg _) (N_nonneg _),?_⟩
    intro y s hy hs
    have ht0 : 0≤s/y := div_nonneg hs.1.le hy.1.le
    have ht1 : s/y≤1 := (div_le_one hy.1).mpr hs.2.le
    simp only [branch,if_pos rfl,if_true,kPlus_zero]
    apply (N_add _ _).trans
    rw [N_smul,N_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ht0,abs_of_nonneg (sq_nonneg _)]
    exact add_le_add (mul_le_of_le_one_left (N_nonneg _) ht1)
      (mul_le_of_le_one_left (N_nonneg _) (pow_le_one₀ ht0 ht1))
  · obtain ⟨C,hC,H⟩ := Input3AllPeriod.nonzero_ratios k n hn
    exact ⟨C,hC.le,fun hy hs => (H hs.1 hs.2.le hy.2.le).1.trans
      (mul_le_of_le_one_right hC.le ((div_le_one hy.1).mpr hs.2.le))⟩

set_option maxHeartbeats 800000 in
theorem lower_integrable {k : ℕ} {n : Label} {g : ℝ → V} (hc : ContinuousOn g band)
    (hg : ∀ l, IntegrableOn (fun s => g s l) band) {y : ℝ} (hy : y∈band) (i : Fin 24) :
    IntervalIntegrable (fun t => (branch true k n y t).mulVec (g t) i) volume 0 y := by
  obtain ⟨C,_,hC⟩ := lower_bound k n
  have sub : Ioo 0 y ⊆ band := Ioo_subset_Ioo_right hy.2.le
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1.le).mpr
  change Integrable (fun t : ℝ => ∑ l : Fin 24, branch true k n y t i l * g t l) (volume.restrict (Ioo 0 y))
  apply integrable_finset_sum (μ:=volume.restrict (Ioo 0 y)) Finset.univ
  intro l _
  have hb : ContinuousOn (fun t => branch true k n y t i l) (Ioo 0 y) :=
    fun t ht => (Input3AllPeriod.source_deriv true k n y ht.1 i l).continuousAt.continuousWithinAt
  have hg' := ((continuous_apply l).comp_continuousOn hc).mono sub
  apply (((hg l).mono_set sub).norm.const_mul C).mono' ((hb.mul hg').aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=y))] with t ht
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply LE.le.trans _ (hC hy ht)
  exact (Finset.single_le_sum (fun j _ => norm_nonneg (branch true k n y t i j)) (Finset.mem_univ l)).trans (row_le _ i)

end Input3ForcedFlux
