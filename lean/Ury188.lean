import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Job 188: Statement U (smooth Urysohn on Point = Fin 4 → ℝ, U1-U5) and the S7 (L9-REAL) instance

Derived from the literal Mathlib lemma `exists_smooth_zero_one_of_isClosed`
(Mathlib/Geometry/Manifold/PartitionOfUnity.lean:497-499, v4.19.0) with self-model
E = H = M = Point, I = 𝓘(ℝ, Point), following the accepted written proof 179 S2-S6.
-/

open Set Metric
open scoped Manifold ContDiff

namespace KWUry188

/-- Same definition as `KWStaticKWDerivatives.Point` (StaticKWDerivatives.lean:10). -/
abbrev Point := Fin 4 → ℝ

/-- The five conclusion clauses of Statement U, each a named conjunct (C1). -/
structure UClauses (K V : Set Point) (χ : Point → ℝ) : Prop where
  U1_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ
  U2_one_near : ∃ W : Set Point, IsOpen W ∧ K ⊆ W ∧ EqOn χ 1 W
  U3_tsupport : tsupport χ ⊆ V
  U4_compact : HasCompactSupport χ
  U5_range : ∀ x, χ x ∈ Icc (0 : ℝ) 1

/-- Statement U (accepted review 179, REVIEW.md:25-28). -/
theorem statementU (K V : Set Point) (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ χ : Point → ℝ, UClauses K V χ := by
  -- S2: thickenings
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hKV
  have h1 : (0 : ℝ) < δ / 3 := by positivity
  have h2 : (0 : ℝ) < 2 * δ / 3 := by positivity
  have h12 : δ / 3 < 2 * δ / 3 := by linarith
  have h2δ : 2 * δ / 3 ≤ δ := by linarith
  have hK1O2 : cthickening (δ / 3) K ⊆ thickening (2 * δ / 3) K :=
    Metric.cthickening_subset_thickening' h2 h12 K
  have hO2K2 : thickening (2 * δ / 3) K ⊆ cthickening (2 * δ / 3) K :=
    Metric.thickening_subset_cthickening _ _
  have hK2V : cthickening (2 * δ / 3) K ⊆ V :=
    (Metric.cthickening_mono h2δ K).trans hδV
  -- S3: instantiate the literal lemma
  have hs : IsClosed (thickening (2 * δ / 3) K)ᶜ := Metric.isOpen_thickening.isClosed_compl
  have ht : IsClosed (cthickening (δ / 3) K) := Metric.isClosed_cthickening
  have hd : Disjoint (thickening (2 * δ / 3) K)ᶜ (cthickening (δ / 3) K) :=
    Set.disjoint_compl_left_iff_subset.mpr hK1O2
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_smooth_zero_one_of_isClosed 𝓘(ℝ, Point) hs ht hd
  -- S6 support bound
  have hsupp : Function.support (⇑f) ⊆ thickening (2 * δ / 3) K := by
    intro x hx
    by_contra hxO
    exact hx (hf0 hxO)
  have hts : tsupport (⇑f) ⊆ cthickening (2 * δ / 3) K :=
    closure_minimal (hsupp.trans hO2K2) Metric.isClosed_cthickening
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · -- S4 (U1)
    exact contMDiff_iff_contDiff.mp f.contMDiff
  · -- S5 (U2)
    refine ⟨thickening (δ / 3) K, Metric.isOpen_thickening, Metric.self_subset_thickening h1 K, ?_⟩
    exact hf1.mono (Metric.thickening_subset_cthickening _ _)
  · -- S6 (U3)
    exact hts.trans hK2V
  · -- S6 (U4)
    exact (hK.cthickening).of_isClosed_subset (isClosed_tsupport _) hts
  · -- S4 (U5)
    exact hf01

/-- The boundary coordinates of a point: `boundaryPoint p = (p 0, p 1, p 2)` (PROOF 179 S7 map `(b, y) ↦ ![b 0, b 1, b 2, y]`). -/
def boundaryPoint (p : Point) : Fin 3 → ℝ := Fin.init p

/-- S7 set K = closure(Qstar × [0,1]). -/
def Kin (Qstar : Set (Fin 3 → ℝ)) : Set Point := {p | boundaryPoint p ∈ Qstar ∧ p 3 ∈ Icc (0 : ℝ) 1}

/-- S7 set V = interior U × (-1,2). -/
def Vout (U : Set (Fin 3 → ℝ)) : Set Point := {p | boundaryPoint p ∈ interior U ∧ p 3 ∈ Ioo (-1 : ℝ) 2}

theorem continuous_boundaryPoint : Continuous boundaryPoint :=
  continuous_pi fun _ => continuous_apply _

theorem isCompact_Kin (Qstar : Set (Fin 3 → ℝ)) (hQ : IsCompact Qstar) : IsCompact (Kin Qstar) := by
  have himg : IsCompact ((fun q : (Fin 3 → ℝ) × ℝ => (Fin.snoc q.1 q.2 : Point)) '' (Qstar ×ˢ Icc (0 : ℝ) 1)) :=
    (hQ.prod isCompact_Icc).image (Continuous.finSnoc continuous_fst continuous_snd)
  have hcl : IsClosed (Kin Qstar) :=
    (hQ.isClosed.preimage continuous_boundaryPoint).inter (isClosed_Icc.preimage (continuous_apply 3))
  refine himg.of_isClosed_subset hcl ?_
  intro p hp
  refine ⟨(boundaryPoint p, p 3), ⟨hp.1, hp.2⟩, ?_⟩
  exact Fin.snoc_init_self p

theorem isOpen_Vout (U : Set (Fin 3 → ℝ)) : IsOpen (Vout U) :=
  (isOpen_interior.preimage continuous_boundaryPoint).inter (isOpen_Ioo.preimage (continuous_apply 3))

/-- S7: the L9-REAL instance (χ_in = χ_out = χ), with `IsCompact Qstar` and `Qstar ⊆ U`, `U` open, as named hypotheses. -/
theorem statementU_L9REAL (Qstar U : Set (Fin 3 → ℝ)) (hQ : IsCompact Qstar) (hUo : IsOpen U)
    (hQU : Qstar ⊆ U) : ∃ χ : Point → ℝ, UClauses (Kin Qstar) (Vout U) χ := by
  refine statementU _ _ (isCompact_Kin Qstar hQ) (isOpen_Vout U) ?_
  intro p hp
  refine ⟨?_, ?_⟩
  · rw [hUo.interior_eq]; exact hQU hp.1
  · exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩

end KWUry188
