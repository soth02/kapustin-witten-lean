import Ury188
import StaticKWDerivatives
import TwoStrandApproximation

/-!
Review-only controls for job 188 (reviewer additions; not part of the submission).
R-SEAM: the submission's local `Point`/`boundaryPoint` agree with the corpus objects
`KWStaticKWDerivatives.Point` (StaticKWDerivatives.lean:10) and
`KWTargetApproximation.boundaryPoint` (work/minimum-kw-target/TwoStrandApproximation.lean:40),
both resolved through the pinned runtime LEAN_PATH (entries 142, 143).
R-HD: compiled refutations of the hypothesis drops the submission did not run.
R-INF: the U1 smoothness index is `∞` (not `ω`).
-/

set_option autoImplicit false

open Set Metric KWUry188
open scoped Manifold ContDiff

namespace KWUry188Review

theorem seam_Point : KWUry188.Point = KWStaticKWDerivatives.Point := rfl

theorem seam_boundaryPoint :
    (KWUry188.boundaryPoint : KWUry188.Point → Fin 3 → ℝ) = KWTargetApproximation.boundaryPoint := by
  funext p i
  fin_cases i <;> rfl

theorem seam_Kin (Qstar : Set (Fin 3 → ℝ)) :
    Kin Qstar = {p : KWUry188.Point | KWTargetApproximation.boundaryPoint p ∈ Qstar ∧ p 3 ∈ Icc (0 : ℝ) 1} := by
  simp only [Kin, seam_boundaryPoint]

theorem seam_Vout (U : Set (Fin 3 → ℝ)) :
    Vout U = {p : KWUry188.Point | KWTargetApproximation.boundaryPoint p ∈ interior U ∧ p 3 ∈ Ioo (-1 : ℝ) 2} := by
  simp only [Vout, seam_boundaryPoint]

/-- Planted seam mutant: a different coordinate selection is NOT the corpus boundaryPoint. -/
theorem seam_mutant_refuted :
    (fun p : KWUry188.Point => (![p 1, p 2, p 3] : Fin 3 → ℝ)) ≠ KWTargetApproximation.boundaryPoint := by
  intro h
  have := congrFun (congrFun h (fun j => if j = 3 then 1 else 0)) 2
  simp [KWTargetApproximation.boundaryPoint] at this

theorem inf_index : ((⊤ : ℕ∞) : WithTop ℕ∞) = ∞ := rfl
theorem inf_ne_omega : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ ω := WithTop.coe_ne_top

theorem not_eqOn_one_univ_of_compact {χ : Point → ℝ} (h1 : EqOn χ 1 univ) (h4 : HasCompactSupport χ) : False := by
  have hs : tsupport χ = univ := by
    apply eq_univ_of_forall; intro x; apply subset_tsupport; show χ x ≠ 0; rw [h1 (mem_univ x)]; exact one_ne_zero
  have : IsCompact (univ : Set Point) := hs ▸ h4
  exact noncompact_univ Point this

/-- R-HD-V: statementU without `IsOpen V` is false (K = V = {0}). -/
theorem review_dropOpenV_refuted : ¬ (∀ (K V : Set Point), IsCompact K → K ⊆ V →
    ∃ χ : Point → ℝ, UClauses K V χ) := by
  intro h
  obtain ⟨χ, hU⟩ := h {0} {0} isCompact_singleton subset_rfl
  obtain ⟨W, hWo, hKW, h1⟩ := hU.U2_one_near
  have hsub : W ⊆ ({0} : Set Point) := by
    intro x hx
    apply hU.U3_tsupport
    apply subset_tsupport
    show χ x ≠ 0
    rw [h1 hx]; exact one_ne_zero
  have hne : (W ∩ {0}ᶜ).Nonempty := by
    have hmem : W ∈ nhds (0 : Point) := hWo.mem_nhds (hKW rfl)
    have := (mem_closure_iff_nhds.mp
      (show (0 : Point) ∈ closure ({0}ᶜ : Set Point) by
        rw [closure_compl, interior_singleton]; exact not_mem_empty _)) W hmem
    simpa [inter_comm] using this
  obtain ⟨x, hxW, hx0⟩ := hne
  exact hx0 (hsub hxW)

/-- R-HD-Q: statementU_L9REAL without `IsCompact Qstar` is false (Qstar = U = univ). -/
theorem review_dropCompactQ_refuted : ¬ (∀ (Qstar U : Set (Fin 3 → ℝ)), IsOpen U → Qstar ⊆ U →
    ∃ χ : Point → ℝ, UClauses (Kin Qstar) (Vout U) χ) := by
  intro h
  obtain ⟨χ, hU⟩ := h univ univ isOpen_univ subset_rfl
  obtain ⟨W, -, hKW, h1⟩ := hU.U2_one_near
  -- Kin univ contains the unbounded line t ↦ (t, 0, 0, 0); χ = 1 there, contradicting compact support
  have hK : ∀ t : ℝ, (fun j : Fin 4 => if j = 0 then t else 0) ∈ Kin (univ : Set (Fin 3 → ℝ)) :=
    fun t => ⟨mem_univ _, by simp⟩
  have hts : ∀ t : ℝ, (fun j : Fin 4 => if j = 0 then t else 0) ∈ tsupport χ := by
    intro t; apply subset_tsupport; show χ _ ≠ 0; rw [h1 (hKW (hK t))]; exact one_ne_zero
  obtain ⟨C, hC⟩ := (hU.U4_compact.isBounded).subset_closedBall 0
  have h := hC (hts (|C| + 1))
  rw [mem_closedBall, dist_zero_right] at h
  have hn : |C| + 1 ≤ ‖(fun j : Fin 4 => if j = 0 then |C| + 1 else (0 : ℝ))‖ := by
    have := norm_le_pi_norm (fun j : Fin 4 => if j = 0 then |C| + 1 else (0 : ℝ)) 0
    simpa [abs_of_pos (by positivity : (0 : ℝ) < |C| + 1)] using this
  linarith [le_abs_self C]

/-- R-HD-Uo: the literal card wording (only `Qstar ⊆ U`, no openness) is false (Qstar = U = {0}),
so the submission's added `hUo` is necessary, not a free strengthening. -/
theorem review_dropOpenU_refuted : ¬ (∀ (Qstar U : Set (Fin 3 → ℝ)), IsCompact Qstar → Qstar ⊆ U →
    ∃ χ : Point → ℝ, UClauses (Kin Qstar) (Vout U) χ) := by
  intro h
  obtain ⟨χ, hU⟩ := h {0} {0} isCompact_singleton subset_rfl
  obtain ⟨W, -, hKW, h1⟩ := hU.U2_one_near
  have hK0 : (0 : Point) ∈ Kin {0} := ⟨rfl, ⟨le_rfl, zero_le_one⟩⟩
  have hV0 : (0 : Point) ∉ Vout {0} := by
    intro hp; have := hp.1; rw [interior_singleton] at this; exact this
  have h0 : χ 0 = 0 := image_eq_zero_of_nmem_tsupport (fun hx => hV0 (hU.U3_tsupport hx))
  have h1' : χ 0 = 1 := h1 (hKW hK0)
  rw [h0] at h1'; exact zero_ne_one h1'

end KWUry188Review
