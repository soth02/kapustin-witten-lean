import MWLitXprimePeriodicSlabExtension766

open Set Filter KWTargetPerturbation
open MWLitXprimePeriodicSlabExtension766 (slabG' slabG'_apply_single slab_hasFDerivAt)
open scoped Topology
set_option autoImplicit false
namespace Input3FiniteForcing

/- Local form of the 766 compact-limit calculation. Each of the four scaled derivative
slots now converges only locally uniformly on the open slab. -/
theorem slab_fderiv_tendstoLocallyUniformlyOn {u : ℕ → Point → KWFmu370.St}
    {g : Fin 4 → Point → KWFmu370.St}
    (hgUnif : ∀ i : Fin 4, TendstoLocallyUniformlyOn (fun n => KWXprimeU1.RhoD (u n) i) (g i) atTop KWMW272.Slab) :
    TendstoLocallyUniformlyOn (fun n => fderiv ℝ (u n)) (slabG' g) atTop KWMW272.Slab := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hx3 : 0 < x 3 := hx.1
  have ht : {y : Point | x 3 / 2 < y 3} ∈ 𝓝 x :=
    (isOpen_lt continuous_const (continuous_apply 3)).mem_nhds (by show x 3 / 2 < x 3; linarith)
  have hδ : 0 < ε * x 3 / 16 := by positivity
  choose A hA hsmall using fun i : Fin 4 =>
    Metric.tendstoLocallyUniformlyOn_iff.mp (hgUnif i) (ε*x 3/16) hδ x hx
  have hi : (⋂ i, A i) ∈ 𝓝[KWMW272.Slab] x := Filter.iInter_mem.mpr hA
  refine ⟨(KWMW272.Slab ∩ {y : Point | x 3/2<y 3}) ∩ ⋂ i, A i,
    inter_mem (inter_mem_nhdsWithin _ ht) hi,?_⟩
  filter_upwards [Filter.eventually_all.mpr hsmall] with n hn y hy
  obtain ⟨⟨hyS,hyt⟩,hyA⟩ := hy
  have hyA' := Set.mem_iInter.mp hyA
  have hy3 : 0 < y 3 := hyS.1
  have hyt' : x 3 / 2 < y 3 := hyt
  rw [dist_eq_norm]
  calc ‖slabG' g y - fderiv ℝ (u n) y‖
      ≤ ∑ i : Fin 4, ‖(slabG' g y - fderiv ℝ (u n) y) (Pi.single i 1)‖ :=
        MWLitXprimeLocalC1Identification760.opNorm_le_sum_partials _
    _ = ∑ i : Fin 4,
          (y 3)⁻¹ * dist (g i y) (KWXprimeU1.RhoD (u n) i y) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ContinuousLinearMap.sub_apply, slabG'_apply_single,
          MWLitXprimeLocalC1Identification760.fderiv_single _ i hy3, ← smul_sub,
          norm_smul, norm_inv, Real.norm_of_nonneg hy3.le, dist_eq_norm]
    _ ≤ ∑ i : Fin 4, (2 / x 3) * (ε * x 3 / 16) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (y 3)⁻¹ ≤ 2 / x 3 := by
          rw [inv_eq_one_div, div_le_div_iff₀ hy3 hx3]
          linarith
        exact mul_le_mul h1 (hn i y (hyA' i)).le dist_nonneg (by positivity)
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
    _ < ε := by linarith

theorem slab_hasFDerivAt_limit {u : ℕ → Point → KWFmu370.St} {U : Point → KWFmu370.St}
    {g : Fin 4 → Point → KWFmu370.St}
    (huC1 : ∀ n, ContDiffOn ℝ 1 (u n) KWMW272.Slab)
    (huPt : ∀ p ∈ KWMW272.Slab, Tendsto (fun n => u n p) atTop (𝓝 (U p)))
    (hgUnif : ∀ i : Fin 4, TendstoLocallyUniformlyOn (fun n => KWXprimeU1.RhoD (u n) i) (g i) atTop KWMW272.Slab)
    {p : Point} (hp : p ∈ KWMW272.Slab) :
    HasFDerivAt U (slabG' g p) p :=
  hasFDerivAt_of_tendstoLocallyUniformlyOn (f := u)
    KWMW272.Slab_open (slab_fderiv_tendstoLocallyUniformlyOn hgUnif)
    (fun n _ hx => slab_hasFDerivAt (huC1 n) hx)
    huPt hp

theorem slab_contDiffOn_limit {u : ℕ → Point → KWFmu370.St} {U : Point → KWFmu370.St}
    {g : Fin 4 → Point → KWFmu370.St}
    (huC1 : ∀ n, ContDiffOn ℝ 1 (u n) KWMW272.Slab)
    (huPt : ∀ p ∈ KWMW272.Slab, Tendsto (fun n => u n p) atTop (𝓝 (U p)))
    (hgUnif : ∀ i : Fin 4, TendstoLocallyUniformlyOn (fun n => KWXprimeU1.RhoD (u n) i) (g i) atTop KWMW272.Slab) :
    ContDiffOn ℝ 1 U KWMW272.Slab := by
  have hS := KWMW272.Slab_open
  have hfd : EqOn (fderiv ℝ U) (slabG' g) KWMW272.Slab := fun p hp =>
    (slab_hasFDerivAt_limit huC1 huPt hgUnif hp).fderiv
  have hcont : ContinuousOn (slabG' g) KWMW272.Slab :=
    (slab_fderiv_tendstoLocallyUniformlyOn hgUnif).continuousOn
      (Eventually.of_forall fun n => (huC1 n).continuousOn_fderiv_of_isOpen hS le_rfl)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm, contDiffOn_succ_iff_fderiv_of_isOpen hS]
  refine ⟨fun p hp => (slab_hasFDerivAt_limit huC1 huPt hgUnif hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hcont.congr hfd

theorem slab_RhoD_eqOn {u : ℕ → Point → KWFmu370.St} {U : Point → KWFmu370.St}
    {g : Fin 4 → Point → KWFmu370.St}
    (huC1 : ∀ n, ContDiffOn ℝ 1 (u n) KWMW272.Slab)
    (huPt : ∀ p ∈ KWMW272.Slab, Tendsto (fun n => u n p) atTop (𝓝 (U p)))
    (hgUnif : ∀ i : Fin 4, TendstoLocallyUniformlyOn (fun n => KWXprimeU1.RhoD (u n) i) (g i) atTop KWMW272.Slab)
    (i : Fin 4) :
    Set.EqOn (KWXprimeU1.RhoD U i) (g i) KWMW272.Slab := by
  intro p hp
  have hp3 : 0 < p 3 := hp.1
  simp only [KWXprimeU1.RhoD, (slab_hasFDerivAt_limit huC1 huPt hgUnif hp).fderiv,
    slabG'_apply_single, smul_smul, mul_inv_cancel₀ hp3.ne', one_smul]


end Input3FiniteForcing
