import RellichHemisphere721
import BochnerModel721
import Mathlib.Topology.MetricSpace.Sequences

/-!
Rule 65 step 3 binding of the I-RELLICH row at the concrete Lean objects of
RellichHemisphere721, plus its controls. The import is a named literature
proposition (a Prop definition): its analytic truth is NOT proved here and is
not assumed by any theorem in this job.

Source, Taubes arXiv 2008.09538 p17 lines 37-42 (page text sha256 in
source-pages.json): "The only novel input for these infinite dimensional analogs
is the Rellich theorem (see for example [F], page 305) which asserts in this case
that the tautological map from the completion of the space of compactly
supported functions on S+ with finite |d(.)|^2 integral to the space of square
integrable functions on S+ takes sequences with bounded |d(.)|^2 integral to
sequences with convergent subsequences with respect to the L2 inner product."

Verdict WEAKER: the Lean hypothesis bounds the graph norm max(|f|_2, |d_i f|_2),
which implies a bound on the |d(.)|^2 integral; so the quote implies IRellich721.
Identification of H0 with the source completion (Dirichlet norm; Poincare on S+)
and density of the smooth tests are Written bridges.
I-BOCHNER: the four pairings of (I.2.8) on the source product (0,inf) x R^2 x S^1
and the operator D are not built here (NOT_REACHED); only the antecedent X bound
is stated, in BochnerModel721.XBound, unproved.
-/
set_option autoImplicit false
noncomputable section
namespace KWKerRealIRellichIBochner721
open Filter Set KWRellichHemisphere721
open scoped Topology ENNReal

/-- I-RELLICH at the concrete hemisphere gradient completion (p17:37-42). -/
def IRellich721 : Prop :=
  KWKerRealImports715.HemisphereRellich KWRellichHemisphere721.inclusion

/-- Non-vacuity of the hypothesis: a bounded sequence in H0 with nonzero image. -/
theorem rellich_hypothesis_nonvacuous :
    ∃ seq : ℕ → H0, (∃ C : ℝ, ∀ n : ℕ, ‖seq n‖ ≤ C) ∧
      ∀ n : ℕ, inclusion (seq n) ≠ 0 :=
  ⟨fun _ => embed witness, ⟨‖embed witness‖, fun _ => le_rfl⟩,
    fun _ => inclusion_embed_witness_ne⟩

/-- Positive twin: the schema holds for the identity of R (Bolzano-Weierstrass). -/
theorem rellich_id_real : KWKerRealImports715.HemisphereRellich (id : ℝ → ℝ) := by
  intro seq ⟨C, hC⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := C))
    (fun n => mem_closedBall_zero_iff.mpr (hC n))
  exact ⟨a, φ, hφ, hlim⟩

/-- The infinite-dimensional sequence space l2(N). -/
abbrev ell2 : Type := lp (fun _ : ℕ => ℝ) 2

noncomputable def unitVec (n : ℕ) : ell2 := lp.single 2 n (1 : ℝ)

theorem norm_unitVec (n : ℕ) : ‖unitVec n‖ = 1 := by
  simp [unitVec, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

/-- Mutant: the schema FAILS for the identity of l2 on its orthonormal basis
(norm topology), so HemisphereRellich is a genuine compactness assertion. -/
theorem not_rellich_id_ell2 : ¬ KWKerRealImports715.HemisphereRellich (id : ell2 → ell2) := by
  intro h
  obtain ⟨L, sub, hsub, hlim⟩ := h unitVec ⟨1, fun n => (norm_unitVec n).le⟩
  have hlim' : Tendsto (fun n => unitVec (sub n)) atTop (𝓝 L) := hlim
  have hcoord : ∀ k : ℕ, L k = 0 := by
    intro k
    have hk : Tendsto (fun n => (unitVec (sub n) : ℕ → ℝ) k) atTop (𝓝 (L k)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp hlim')
      have := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (unitVec (sub n) - L) k
      simpa using this
    have hev : (fun n => (unitVec (sub n) : ℕ → ℝ) k) =ᶠ[atTop] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_gt_atTop k] with n hn
      have hne : k ≠ sub n := Nat.ne_of_lt (lt_of_lt_of_le hn (hsub.id_le n))
      unfold unitVec
      exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 (sub n) (1 : ℝ) hne
    exact tendsto_nhds_unique hk (tendsto_const_nhds.congr' hev.symm)
  have hL : L = 0 := lp.ext (funext fun k => by rw [hcoord k]; rfl)
  have hn := hlim'.norm
  rw [hL, norm_zero] at hn
  have h1 : Tendsto (fun n => ‖unitVec (sub n)‖) atTop (𝓝 (1 : ℝ)) := by
    simp only [norm_unitVec]; exact tendsto_const_nhds
  have := tendsto_nhds_unique hn h1
  norm_num at this

end KWKerRealIRellichIBochner721
