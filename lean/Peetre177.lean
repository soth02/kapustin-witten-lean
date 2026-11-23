import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Job energy-peetre-c5-lean-177: abstract Peetre lemma (accepted written R-088 scope, review 169)

E real Hilbert, F G real normed (not assumed complete), H R continuous linear, R compact,
‖v‖ ≤ C(‖Hv‖+‖Rv‖).  N := ker H.  (a) N closed, finite-dimensional; (b) ∃ c>0, ‖v‖ ≤ c‖Hv‖ on
Nᗮ; (c) range H closed; (d) N = ⊥ → global bound.  Pure Mathlib.  Route: (a) Riesz
(`FiniteDimensional.of_isCompact_closedBall₀`) + antilipschitz closed embedding of R on N;
(b) contradiction sequence, compact subsequence of R u, and the closed embedding v ↦ (Hv, Rv).
-/

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace Peetre177

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The Peetre estimate (P). -/
def PeetreEst (H : E →L[ℝ] F) (R : E →L[ℝ] G) (C : ℝ) : Prop :=
  ∀ v : E, ‖v‖ ≤ C * (‖H v‖ + ‖R v‖)

omit [CompleteSpace E] in
theorem ker_closed (H : E →L[ℝ] F) : IsClosed (LinearMap.ker H : Set E) :=
  ContinuousLinearMap.isClosed_ker H

/-- (a) the kernel is finite-dimensional. -/
theorem ker_finiteDimensional (H : E →L[ℝ] F) (R : E →L[ℝ] G)
    (hR : IsCompactOperator R) (C : ℝ) (hC : 0 < C) (hP : PeetreEst H R C) :
    FiniteDimensional ℝ (LinearMap.ker H) := by
  haveI : CompleteSpace (LinearMap.ker H) := (ker_closed H).completeSpace_coe
  let f : LinearMap.ker H →L[ℝ] G := R.comp (LinearMap.ker H).subtypeL
  have hf : IsCompactOperator ((f : LinearMap.ker H →ₗ[ℝ] G) : LinearMap.ker H → G) :=
    hR.comp_clm (LinearMap.ker H).subtypeL
  have hbound : ∀ x : LinearMap.ker H, ‖x‖ ≤ (⟨C, hC.le⟩ : NNReal) * ‖f x‖ := by
    intro x
    have hx : H x = 0 := LinearMap.mem_ker.mp x.2
    have h := hP x
    rw [hx, norm_zero, zero_add] at h
    simpa [f] using h
  have hanti := f.antilipschitz_of_bound hbound
  have hemb := hanti.isClosedEmbedding f.uniformContinuous
  have hK := hf.isCompact_closure_image_closedBall 1
  have hball : IsCompact (Metric.closedBall (0 : LinearMap.ker H) 1) :=
    (hemb.isInducing.isCompact_preimage hemb.isClosed_range hK).of_isClosed_subset
      Metric.isClosed_closedBall (fun x hx => subset_closure ⟨x, hx, rfl⟩)
  exact FiniteDimensional.of_isCompact_closedBall₀ ℝ one_pos hball

/-- (b) lower bound on the orthogonal complement of the kernel. -/
theorem bound_on_orth (H : E →L[ℝ] F) (R : E →L[ℝ] G)
    (hR : IsCompactOperator R) (C : ℝ) (hC : 0 < C) (hP : PeetreEst H R C) :
    ∃ c > 0, ∀ v ∈ (LinearMap.ker H)ᗮ, ‖v‖ ≤ c * ‖H v‖ := by
  by_contra hcon
  push_neg at hcon
  have hseq : ∀ n : ℕ, ∃ u ∈ (LinearMap.ker H)ᗮ, ‖u‖ = 1 ∧ ‖H u‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨v, hvN, hv⟩ := hcon ((n : ℝ) + 1) (by positivity)
    have hv0 : v ≠ 0 := by
      intro h; subst h; simp at hv
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    refine ⟨‖v‖⁻¹ • v, Submodule.smul_mem _ _ hvN, norm_smul_inv_norm hv0, ?_⟩
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, le_div_iff₀ (by positivity)]
    rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_one hvpos]
    linarith
  choose u huN hu1 huH using hseq
  have huball : ∀ n, R (u n) ∈ closure (R '' Metric.closedBall 0 1) := fun n =>
    subset_closure ⟨u n, by simp [hu1 n], rfl⟩
  obtain ⟨y, -, φ, hφ, hlim⟩ :=
    (hR.isCompact_closure_image_closedBall (f := (R : E →ₗ[ℝ] G)) 1).tendsto_subseq huball
  have hH0 : Tendsto (fun n => H (u n)) atTop (𝓝 0) :=
    squeeze_zero_norm huH tendsto_one_div_add_atTop_nhds_zero_nat
  let T : E →L[ℝ] F × G := H.prod R
  have hTb : ∀ v : E, ‖v‖ ≤ (⟨2 * C, by positivity⟩ : NNReal) * ‖T v‖ := by
    intro v
    have h1 : ‖H v‖ ≤ ‖T v‖ := by simpa [T] using norm_fst_le (T v)
    have h2 : ‖R v‖ ≤ ‖T v‖ := by simpa [T] using norm_snd_le (T v)
    have := hP v
    simp only [NNReal.coe_mk]
    nlinarith
  have hanti := T.antilipschitz_of_bound hTb
  have hemb := hanti.isClosedEmbedding T.uniformContinuous
  have hTlim : Tendsto (fun n => T (u (φ n))) atTop (𝓝 ((0 : F), y)) :=
    (hH0.comp hφ.tendsto_atTop).prodMk_nhds hlim
  obtain ⟨w, hw⟩ : ((0 : F), y) ∈ Set.range T :=
    hemb.isClosed_range.mem_of_tendsto hTlim (Eventually.of_forall fun n => ⟨_, rfl⟩)
  have hwlim : Tendsto (fun n => u (φ n)) atTop (𝓝 w) := by
    rw [hemb.isInducing.tendsto_nhds_iff, hw]
    exact hTlim
  have hHw : H w = 0 := by
    have := congrArg Prod.fst hw
    simpa [T] using this
  have hwN : w ∈ (LinearMap.ker H)ᗮ :=
    (Submodule.isClosed_orthogonal _).mem_of_tendsto hwlim
      (Eventually.of_forall fun n => huN (φ n))
  have hw1 : ‖w‖ = 1 := by
    have h := hwlim.norm
    simp only [hu1] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  have hww : inner w w = (0 : ℝ) :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_ker.mpr hHw) hwN
  have : w = 0 := inner_self_eq_zero.mp hww
  rw [this, norm_zero] at hw1
  exact zero_ne_one hw1

/-- (c) the range is closed. -/
theorem range_closed (H : E →L[ℝ] F) (R : E →L[ℝ] G)
    (hR : IsCompactOperator R) (C : ℝ) (hC : 0 < C) (hP : PeetreEst H R C) :
    IsClosed (Set.range H) := by
  obtain ⟨c, hc, hb⟩ := bound_on_orth H R hR C hC hP
  haveI := ker_finiteDimensional H R hR C hC hP
  let K := (LinearMap.ker H)ᗮ
  haveI : CompleteSpace K := (Submodule.isClosed_orthogonal _).completeSpace_coe
  let g : K →L[ℝ] F := H.comp K.subtypeL
  have hg : ∀ x : K, ‖x‖ ≤ (⟨c, hc.le⟩ : NNReal) * ‖g x‖ := fun x => by
    simpa [g] using hb x x.2
  have hcl := (g.antilipschitz_of_bound hg).isClosed_range g.uniformContinuous
  have hrange : Set.range H = Set.range g := by
    ext z; constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨y, hy, x, hx, rfl⟩ := (LinearMap.ker H).exists_add_mem_mem_orthogonal v
      refine ⟨⟨x, hx⟩, ?_⟩
      simp [g, map_add, LinearMap.mem_ker.mp hy]
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  rw [hrange]; exact hcl

/-- (d) trivial kernel gives a global bound. -/
theorem global_bound (H : E →L[ℝ] F) (R : E →L[ℝ] G)
    (hR : IsCompactOperator R) (C : ℝ) (hC : 0 < C) (hP : PeetreEst H R C)
    (hN : LinearMap.ker H = ⊥) :
    ∃ c > 0, ∀ v : E, ‖v‖ ≤ c * ‖H v‖ := by
  obtain ⟨c, hc, hb⟩ := bound_on_orth H R hR C hC hP
  refine ⟨c, hc, fun v => hb v ?_⟩
  rw [hN, Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

/-- The abstract Peetre lemma, clauses (a)-(d) of the accepted written scope (review 169). -/
theorem peetre_abstract (H : E →L[ℝ] F) (R : E →L[ℝ] G)
    (hR : IsCompactOperator R) (C : ℝ) (hC : 0 < C) (hP : PeetreEst H R C) :
    (IsClosed (LinearMap.ker H : Set E) ∧ FiniteDimensional ℝ (LinearMap.ker H)) ∧
    (∃ c > 0, ∀ v ∈ (LinearMap.ker H)ᗮ, ‖v‖ ≤ c * ‖H v‖) ∧
    IsClosed (Set.range H) ∧
    (LinearMap.ker H = ⊥ → ∃ c > 0, ∀ v : E, ‖v‖ ≤ c * ‖H v‖) :=
  ⟨⟨ker_closed H, ker_finiteDimensional H R hR C hC hP⟩, bound_on_orth H R hR C hC hP,
    range_closed H R hR C hC hP, global_bound H R hR C hC hP⟩

end Peetre177
