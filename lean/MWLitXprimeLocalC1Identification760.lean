import MWLitXprimeUniformSlotLimit755
set_option autoImplicit false
open Set Filter
open scoped Topology
open KWTargetPerturbation
open MWLitXprimeUniformSlotLimit755
namespace MWLitXprimeLocalC1Identification760

/-! Job mwlit-x2b-760-de9e65 (MW-LIT-L3B-Y4-XPRIME-X2B-LOCAL-C1-IDENTIFICATION-Lean), contract 752 unit X2b.
At k = mu = 0, gamma = 1/3, period 6, rho(y) = y, Q = Q0box 0: the X2a limits are identified on the open cell.
Dividing the X2a `RhoD` slots by `p 3` gives locally uniform convergence of the chart derivatives to an explicit
assembled operator; Mathlib's `hasFDerivAt_of_tendstoLocallyUniformlyOn` then makes it the derivative of `uLim q`.
Nothing about tangential walls, Slab periodicity, the trace or `HmuSub` membership is asserted. -/

/-- T6: on `Point` with its sup norm, a continuous linear map is bounded by the sum of its four partials. -/
theorem opNorm_le_sum_partials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Point →L[ℝ] E) : ‖L‖ ≤ ∑ i : Fin 4, ‖L (Pi.single i 1)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _) fun v => ?_
  have hv : v = ∑ i : Fin 4, v i • (Pi.single i (1 : ℝ) : Point) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  calc ‖L v‖ = ‖∑ i : Fin 4, v i • L (Pi.single i 1)‖ := by
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul]
    _ ≤ ∑ i : Fin 4, ‖v i • L (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, ‖v‖ * ‖L (Pi.single i 1)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) (norm_nonneg _)
    _ = (∑ i : Fin 4, ‖L (Pi.single i 1)‖) * ‖v‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The candidate derivative of `uLim q` at `p`, assembled from the four scaled slots `(p 3)⁻¹ • gLim q i p`. -/
noncomputable def G' (q : ℕ → KWXprimeU1.Xprime) (p : Point) : Point →L[ℝ] KWFmu370.St :=
  ∑ i : Fin 4, (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).smulRight ((p 3)⁻¹ • gLim q i p)

theorem G'_apply_single (q : ℕ → KWXprimeU1.Xprime) (p : Point) (i : Fin 4) :
    G' q p (Pi.single i 1) = (p 3)⁻¹ • gLim q i p := by
  simp [G', ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply]

/-- Each member's chart field is `C^1` on the open cell (its `XPred` witness, restricted and transported). -/
theorem fn_contDiffOn (r : KWXprimeU1.Xprime) :
    ContDiffOn ℝ 1 (KWHmu396.Tq 0 0 r.val) (KWMW268.Q0box 0) := by
  obtain ⟨u, hu, -, huq, -, -⟩ := r.property
  exact (hu.mono KWXprimeU1.Q_sub_slab).congr fun x hx => (huq hx).symm

theorem fn_hasFDerivAt (r : KWXprimeU1.Xprime) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    HasFDerivAt (KWHmu396.Tq 0 0 r.val) (fderiv ℝ (KWHmu396.Tq 0 0 r.val) p) p :=
  (((fn_contDiffOn r).differentiableOn le_rfl).differentiableAt
    ((KWMW268Open286.Q0box_open 0).mem_nhds hp)).hasFDerivAt

theorem fderiv_single (f : Point → KWFmu370.St) (i : Fin 4) {p : Point} (hp : 0 < p 3) :
    fderiv ℝ f p (Pi.single i 1) = (p 3)⁻¹ • KWXprimeU1.RhoD f i p := by
  simp only [KWXprimeU1.RhoD, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

/-- Locally uniform convergence of the chart derivatives on the open cell: near `x`, `p 3 > x 3 / 2`. -/
theorem fderiv_tendstoLocallyUniformlyOn {q : ℕ → KWXprimeU1.Xprime} (hq : CauchySeq q) :
    TendstoLocallyUniformlyOn (fun n => fderiv ℝ (KWHmu396.Tq 0 0 (q n).val)) (G' q) atTop
      (KWMW268.Q0box 0) := by
  have hG := (x2a_uniform_slot_limit hq).2.1
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hx3 : 0 < x 3 := hx.2.1
  have ht : {y : Point | x 3 / 2 < y 3} ∈ 𝓝 x :=
    (isOpen_lt continuous_const (continuous_apply 3)).mem_nhds (by show x 3 / 2 < x 3; linarith)
  refine ⟨KWMW268.Q0box 0 ∩ {y : Point | x 3 / 2 < y 3}, inter_mem_nhdsWithin _ ht, ?_⟩
  have hδ : 0 < ε * x 3 / 16 := by positivity
  have hev : ∀ᶠ n in atTop, ∀ i : Fin 4, ∀ y ∈ KWMW268.Q0box 0,
      dist (gLim q i y) (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 (q n).val) i y) < ε * x 3 / 16 :=
    Filter.eventually_all.2 fun i => Metric.tendstoUniformlyOn_iff.1 (hG i) _ hδ
  filter_upwards [hev] with n hn y hy
  obtain ⟨hyQ, hyt⟩ := hy
  have hy3 : 0 < y 3 := hyQ.2.1
  have hyt' : x 3 / 2 < y 3 := hyt
  rw [dist_eq_norm]
  calc ‖G' q y - fderiv ℝ (KWHmu396.Tq 0 0 (q n).val) y‖
      ≤ ∑ i : Fin 4, ‖(G' q y - fderiv ℝ (KWHmu396.Tq 0 0 (q n).val) y) (Pi.single i 1)‖ :=
        opNorm_le_sum_partials _
    _ = ∑ i : Fin 4,
          (y 3)⁻¹ * dist (gLim q i y) (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 (q n).val) i y) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ContinuousLinearMap.sub_apply, G'_apply_single, fderiv_single _ i hy3, ← smul_sub,
          norm_smul, norm_inv, Real.norm_of_nonneg hy3.le, dist_eq_norm]
    _ ≤ ∑ i : Fin 4, (2 / x 3) * (ε * x 3 / 16) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (y 3)⁻¹ ≤ 2 / x 3 := by
          rw [inv_eq_one_div, div_le_div_iff₀ hy3 hx3]
          linarith
        exact mul_le_mul h1 (hn i y hyQ).le dist_nonneg (by positivity)
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
    _ < ε := by linarith

theorem uLim_hasFDerivAt {q : ℕ → KWXprimeU1.Xprime} (hq : CauchySeq q) {p : Point}
    (hp : p ∈ KWMW268.Q0box 0) : HasFDerivAt (uLim q) (G' q p) p :=
  hasFDerivAt_of_tendstoLocallyUniformlyOn (f := fun n => KWHmu396.Tq 0 0 (q n).val)
    (KWMW268Open286.Q0box_open 0) (fderiv_tendstoLocallyUniformlyOn hq)
    (fun n _ hx => fn_hasFDerivAt (q n) hx)
    (fun _ hx => (x2a_uniform_slot_limit hq).1.tendsto_at hx) hp

theorem uLim_contDiffOn {q : ℕ → KWXprimeU1.Xprime} (hq : CauchySeq q) :
    ContDiffOn ℝ 1 (uLim q) (KWMW268.Q0box 0) := by
  have hQ := KWMW268Open286.Q0box_open 0
  have hfd : EqOn (fderiv ℝ (uLim q)) (G' q) (KWMW268.Q0box 0) := fun p hp =>
    (uLim_hasFDerivAt hq hp).fderiv
  have hcont : ContinuousOn (G' q) (KWMW268.Q0box 0) :=
    (fderiv_tendstoLocallyUniformlyOn hq).continuousOn
      (Eventually.of_forall fun n => (fn_contDiffOn (q n)).continuousOn_fderiv_of_isOpen hQ le_rfl)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm, contDiffOn_succ_iff_fderiv_of_isOpen hQ]
  refine ⟨fun p hp => (uLim_hasFDerivAt hq hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hcont.congr hfd

theorem gLim_eqOn_RhoD {q : ℕ → KWXprimeU1.Xprime} (hq : CauchySeq q) (i : Fin 4) :
    Set.EqOn (gLim q i) (KWXprimeU1.RhoD (uLim q) i) (KWMW268.Q0box 0) := by
  intro p hp
  have hp3 : 0 < p 3 := hp.2.1
  simp only [KWXprimeU1.RhoD, (uLim_hasFDerivAt hq hp).fderiv, G'_apply_single, smul_smul,
    mul_inv_cancel₀ hp3.ne', one_smul]

theorem x2b_local_c1_identification {q : ℕ → KWXprimeU1.Xprime} (hq : CauchySeq q) :
    ContDiffOn ℝ 1 (uLim q) (KWMW268.Q0box 0) ∧
    (∀ p ∈ KWMW268.Q0box 0,
      Filter.Tendsto (fun n => KWHmu396.Tq 0 0 (q n).val p) Filter.atTop (nhds (uLim q p))) ∧
    (∀ i : Fin 4, ∀ p ∈ KWMW268.Q0box 0,
      Filter.Tendsto (fun n => KWXprimeU1.RhoD (KWHmu396.Tq 0 0 (q n).val) i p)
        Filter.atTop (nhds (gLim q i p))) ∧
    (∀ i : Fin 4, Set.EqOn (gLim q i) (KWXprimeU1.RhoD (uLim q) i) (KWMW268.Q0box 0)) := by
  exact ⟨uLim_contDiffOn hq, fun p hp => (x2a_uniform_slot_limit hq).1.tendsto_at hp,
    fun i p hp => ((x2a_uniform_slot_limit hq).2.1 i).tendsto_at hp, gLim_eqOn_RhoD hq⟩

end MWLitXprimeLocalC1Identification760
