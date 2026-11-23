import MWLitXprimeSlabUniformCauchy763
import X3bTrace361
set_option autoImplicit false
open Set Filter
open scoped Topology
open KWTargetPerturbation
open MWLitXprimeUniformSlotLimit755
namespace MWLitXprimePeriodicSlabExtension766

/-! Job mwlit-x3a2-766-8693e4 (MW-LIT-L3B-Y4-XPRIME-X3A2-PERIODIC-SLAB-EXTENSION-766-Lean), contract 752 unit X3a,
second half (review 752 F7 split). At k = mu = 0, gamma = 1/3, period 6, rho(y) = y, Q = Q0box 0, Slab = {0 < y < 4}:
from the Slab-uniform Cauchy witnesses `u n` and `RhoD (u n) i` of `x3a1_slab_uniform_cauchy`, construct the
pointwise/uniform Slab limit `U = slabLim u`, prove `ContDiffOn ℝ 1 U Slab` and `RhoD` identification on `Slab`,
`PeriodicInterior 0 U`, agreement with `uLim q` and `gLim q i` on `Q0box 0`, `TraceBC U` via
`KWXprimeX3b361.traceBC_of_uniform`, and `RhoBound M` via `KWXprimeU1.RhoBound_congr`. -/

/-- Pointwise limit on `Slab` of a field sequence through `KWFprimeLimit261.tailLimSt`. -/
noncomputable def slabLim (F : ℕ → Point → KWFmu370.St) (p : Point) : KWFmu370.St :=
  KWFprimeLimit261.tailLimSt (fun n => F n p)

/-- First discriminator: a Slab-uniformly Cauchy sequence (`≤ ε` form from `x3a1_slab_uniform_cauchy`) converges
pointwise and uniformly on `Slab` (including the strict `< ε` uniform bound consumed by `traceBC_of_uniform`)
to its explicit `tailLimSt` limit `slabLim F`. -/
theorem slab_uniform_limit (F : ℕ → Point → KWFmu370.St)
    (hcs : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ p ∈ KWMW272.Slab, ‖F m p - F n p‖ ≤ ε) :
    (∀ p ∈ KWMW272.Slab, Tendsto (fun n => F n p) atTop (𝓝 (slabLim F p))) ∧
    TendstoUniformlyOn F (slabLim F) atTop KWMW272.Slab ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ KWMW272.Slab, ‖F n p - slabLim F p‖ < ε) := by
  have hpt : ∀ p ∈ KWMW272.Slab, Tendsto (fun n => F n p) atTop (𝓝 (slabLim F p)) := by
    intro p hp
    have hc : CauchySeq fun n => F n p := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := hcs (ε / 2) (half_pos hε)
      exact ⟨N, fun m hm n hn => by
        rw [dist_eq_norm]; exact (hN m hm n hn p hp).trans_lt (half_lt_self hε)⟩
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    unfold slabLim
    rw [KWFprimeLimit261.tailLimSt_eq hx]
    exact hx
  have hunif_lt : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ KWMW272.Slab, ‖F n p - slabLim F p‖ < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcs (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn p hp => ?_⟩
    have ht : Tendsto (fun m => ‖F n p - F m p‖) atTop (𝓝 ‖F n p - slabLim F p‖) :=
      ((hpt p hp).const_sub _).norm
    have hle : ‖F n p - slabLim F p‖ ≤ ε / 2 :=
      le_of_tendsto ht (eventually_atTop.2 ⟨N, fun m hm => hN n hn m hm p hp⟩)
    exact hle.trans_lt (half_lt_self hε)
  refine ⟨hpt, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_, hunif_lt⟩
  obtain ⟨N, hN⟩ := hunif_lt ε hε
  refine eventually_atTop.2 ⟨N, fun n hn p hp => ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact hN n hn p hp

/-- Periodicity on `Slab` passes to `slabLim F`. -/
theorem periodicInterior_slabLim {F : ℕ → Point → KWFmu370.St}
    (hper : ∀ n, KWGraph545.PeriodicInterior 0 (F n)) :
    KWGraph545.PeriodicInterior 0 (slabLim F) := by
  intro p hp j
  unfold slabLim
  congr 1
  funext n
  exact hper n p hp j

/-- Candidate Fréchet derivative on `Slab`, assembled from four height-scaled slot limits `(p 3)⁻¹ • g i p`. -/
noncomputable def slabG' (g : Fin 4 → Point → KWFmu370.St) (p : Point) : Point →L[ℝ] KWFmu370.St :=
  ∑ i : Fin 4, (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).smulRight ((p 3)⁻¹ • g i p)

theorem slabG'_apply_single (g : Fin 4 → Point → KWFmu370.St) (p : Point) (i : Fin 4) :
    slabG' g p (Pi.single i 1) = (p 3)⁻¹ • g i p := by
  simp [slabG', ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply]

theorem slab_hasFDerivAt {u : Point → KWFmu370.St} (hu : ContDiffOn ℝ 1 u KWMW272.Slab)
    {p : Point} (hp : p ∈ KWMW272.Slab) :
    HasFDerivAt u (fderiv ℝ u p) p :=
  (((hu.differentiableOn le_rfl).differentiableAt
    (KWMW272.Slab_open.mem_nhds hp))).hasFDerivAt

/-- Locally uniform convergence of the Fréchet derivatives on all of `Slab`: near `x ∈ Slab`, `y 3 > x 3 / 2 > 0`. -/
theorem slab_fderiv_tendstoLocallyUniformlyOn {u : ℕ → Point → KWFmu370.St}
    {g : Fin 4 → Point → KWFmu370.St}
    (hgUnif : ∀ i : Fin 4, TendstoUniformlyOn (fun n => KWXprimeU1.RhoD (u n) i) (g i) atTop KWMW272.Slab) :
    TendstoLocallyUniformlyOn (fun n => fderiv ℝ (u n)) (slabG' g) atTop KWMW272.Slab := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hx3 : 0 < x 3 := hx.1
  have ht : {y : Point | x 3 / 2 < y 3} ∈ 𝓝 x :=
    (isOpen_lt continuous_const (continuous_apply 3)).mem_nhds (by show x 3 / 2 < x 3; linarith)
  refine ⟨KWMW272.Slab ∩ {y : Point | x 3 / 2 < y 3}, inter_mem_nhdsWithin _ ht, ?_⟩
  have hδ : 0 < ε * x 3 / 16 := by positivity
  have hev : ∀ᶠ n in atTop, ∀ i : Fin 4, ∀ y ∈ KWMW272.Slab,
      dist (g i y) (KWXprimeU1.RhoD (u n) i y) < ε * x 3 / 16 :=
    Filter.eventually_all.2 fun i => Metric.tendstoUniformlyOn_iff.1 (hgUnif i) _ hδ
  filter_upwards [hev] with n hn y hy
  obtain ⟨hyS, hyt⟩ := hy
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
        exact mul_le_mul h1 (hn i y hyS).le dist_nonneg (by positivity)
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
    _ < ε := by linarith

theorem slab_hasFDerivAt_limit {u : ℕ → Point → KWFmu370.St} {U : Point → KWFmu370.St}
    {g : Fin 4 → Point → KWFmu370.St}
    (huC1 : ∀ n, ContDiffOn ℝ 1 (u n) KWMW272.Slab)
    (huPt : ∀ p ∈ KWMW272.Slab, Tendsto (fun n => u n p) atTop (𝓝 (U p)))
    (hgUnif : ∀ i : Fin 4, TendstoUniformlyOn (fun n => KWXprimeU1.RhoD (u n) i) (g i) atTop KWMW272.Slab)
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
    (hgUnif : ∀ i : Fin 4, TendstoUniformlyOn (fun n => KWXprimeU1.RhoD (u n) i) (g i) atTop KWMW272.Slab) :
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
    (hgUnif : ∀ i : Fin 4, TendstoUniformlyOn (fun n => KWXprimeU1.RhoD (u n) i) (g i) atTop KWMW272.Slab)
    (i : Fin 4) :
    Set.EqOn (KWXprimeU1.RhoD U i) (g i) KWMW272.Slab := by
  intro p hp
  have hp3 : 0 < p 3 := hp.1
  simp only [KWXprimeU1.RhoD, (slab_hasFDerivAt_limit huC1 huPt hgUnif hp).fderiv,
    slabG'_apply_single, smul_smul, mul_inv_cancel₀ hp3.ne', one_smul]

theorem eqOn_uLim_of_eqOn_Tq {q : ℕ → KWXprimeU1.Xprime} {u : ℕ → Point → KWFmu370.St}
    (huEq : ∀ n, Set.EqOn (u n) (KWHmu396.Tq 0 0 (q n).val) (KWMW268.Q0box 0)) :
    Set.EqOn (slabLim u) (uLim q) (KWMW268.Q0box 0) := by
  intro p hp
  unfold slabLim uLim
  congr 1
  funext n
  exact huEq n hp

theorem eqOn_gLim_of_eqOn_uLim {q : ℕ → KWXprimeU1.Xprime} (hq : CauchySeq q)
    {U : Point → KWFmu370.St} (hU : Set.EqOn U (uLim q) (KWMW268.Q0box 0)) (i : Fin 4) :
    Set.EqOn (KWXprimeU1.RhoD U i) (gLim q i) (KWMW268.Q0box 0) := by
  have hx2b := (MWLitXprimeLocalC1Identification760.x2b_local_c1_identification hq).2.2.2 i
  intro p hp
  exact (KWXprimeCore292.RhoD_congr hU i hp).trans (hx2b hp).symm

theorem x3a_periodic_slab_extension {q : ℕ → KWXprimeU1.Xprime} (hq : CauchySeq q) :
    ∃ U : Point → KWFmu370.St,
      ContDiffOn ℝ 1 U KWMW272.Slab ∧
      KWGraph545.PeriodicInterior 0 U ∧
      Set.EqOn U (uLim q) (KWMW268.Q0box 0) ∧
      (∀ i : Fin 4, Set.EqOn (KWXprimeU1.RhoD U i) (gLim q i) (KWMW268.Q0box 0)) ∧
      KWXprimeU1.TraceBC U ∧
      (∃ M : ℝ, 0 ≤ M ∧ KWFprime255.RhoBound M U ∧
        ∀ i : Fin 4, KWFprime255.RhoBound M (KWXprimeU1.RhoD U i)) := by
  obtain ⟨u, huC1, huPer, huEq, huTr, -, huCauchy, hRhoDCauchy⟩ :=
    MWLitXprimeSlabUniformCauchy763.x3a1_slab_uniform_cauchy hq
  have hU_lim := slab_uniform_limit u huCauchy
  have hG_lim : ∀ i : Fin 4,
      (∀ p ∈ KWMW272.Slab, Tendsto (fun n => KWXprimeU1.RhoD (u n) i p) atTop
        (𝓝 (slabLim (fun n => KWXprimeU1.RhoD (u n) i) p))) ∧
      TendstoUniformlyOn (fun n => KWXprimeU1.RhoD (u n) i)
        (slabLim (fun n => KWXprimeU1.RhoD (u n) i)) atTop KWMW272.Slab ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ KWMW272.Slab,
        ‖KWXprimeU1.RhoD (u n) i p - slabLim (fun k => KWXprimeU1.RhoD (u k) i) p‖ < ε) :=
    fun i => slab_uniform_limit (fun n => KWXprimeU1.RhoD (u n) i) (hRhoDCauchy i)
  have hUC1 : ContDiffOn ℝ 1 (slabLim u) KWMW272.Slab :=
    slab_contDiffOn_limit huC1 hU_lim.1 (fun i => (hG_lim i).2.1)
  have hUPer : KWGraph545.PeriodicInterior 0 (slabLim u) :=
    periodicInterior_slabLim huPer
  have hU_eq : Set.EqOn (slabLim u) (uLim q) (KWMW268.Q0box 0) :=
    eqOn_uLim_of_eqOn_Tq huEq
  have hG_eq : ∀ i : Fin 4, Set.EqOn (KWXprimeU1.RhoD (slabLim u) i) (gLim q i) (KWMW268.Q0box 0) :=
    eqOn_gLim_of_eqOn_uLim hq hU_eq
  have hUTr : KWXprimeU1.TraceBC (slabLim u) :=
    KWXprimeX3b361.traceBC_of_uniform u (slabLim u) huTr hUC1 hU_lim.2.2
  obtain ⟨-, -, M, hM0, hMu, hMg⟩ := MWLitXprimeUniformSlotLimit755.x2a_uniform_slot_limit hq
  refine ⟨slabLim u, hUC1, hUPer, hU_eq, hG_eq, hUTr, M, hM0,
    KWXprimeU1.RhoBound_congr hU_eq.symm hMu,
    fun i => KWXprimeU1.RhoBound_congr (hG_eq i).symm (hMg i)⟩

end MWLitXprimePeriodicSlabExtension766
