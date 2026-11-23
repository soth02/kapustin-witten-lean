import XprimeCore292
import FprimeNorm257

/-! Job xprime-install-295-f84b34 (MW-LIT-L3B-Y4-XPRIME-NORM-INSTALL-Lean), contract 275 U3.
On the literal subtype `KWXprimeU1.Xprime` and the literal five-field formula `KWXprimeCore292.Nx` (imported, not
reproved): the triangle inequality and absolute homogeneity of `Nx`, `Nx 0 = 0`, `Nx (-q) = Nx q`, and the
`Norm` / `NormedAddCommGroup` / `NormedSpace ℝ` structure on `Xprime` whose norm is `Nx` by definition
(`NormedAddCommGroup.ofCore`, `NormedSpace.ofCore`). The field-level helpers are the accepted
`KWFprime257.{VSet,HSet}_{add,smul}_le`, imported from a statement-preserving rebuild of the pinned
`FprimeNorm257.lean` source (byte-identical, SHA256 6720744a...) on the 292/286 dependency path.
Field and derivative add/smul laws are obtained on the open cell from the `XPred` witnesses through `Nx_rep`,
`KWXprimeU1.RhoD_add/RhoD_smul` (valid on `Slab ⊇ Q0box 0`) and `NN_congr`; the zero extension off the cell is
never used. No completeness. -/
noncomputable section
set_option autoImplicit false

namespace KWXprimeNorm295
open Set
open KWTargetPerturbation KWFmu370 KWFprime255 KWXprimeCore292

/-- A `XPred` witness of `q` with its uniform constant (the trace condition is not needed here). -/
theorem wit (q : KWXprimeU1.Xprime) :
    ∃ u : Point → St, ContDiffOn ℝ 1 u KWMW272.Slab ∧
      EqOn u (KWHmu396.Tq 0 0 q.val) (KWMW268.Q0box 0) ∧
      ∃ C : ℝ, 0 ≤ C ∧ RhoBound C u ∧ ∀ i : Fin 4, RhoBound C (KWXprimeU1.RhoD u i) := by
  obtain ⟨u, hu, -, huq, ⟨C, hC, hCu, hCi⟩, -⟩ := q.property
  exact ⟨u, hu, huq, C, hC, hCu, hCi⟩

theorem bdd {C : ℝ} (hC : 0 ≤ C) {F : Point → St} (h : RhoBound C F) :
    BddAbove (VSet F) ∧ BddAbove (HSet F) :=
  ⟨VSet_bdd hC h, HSet_bdd hC h⟩

/-- Field-level triangle inequality for `NN` (accepted 257 helpers). -/
theorem NN_add_le {F G : Point → St} (hF : BddAbove (VSet F) ∧ BddAbove (HSet F))
    (hG : BddAbove (VSet G) ∧ BddAbove (HSet G)) : NN (F + G) ≤ NN F + NN G := by
  have h1 := KWFprime257.VSet_add_le hF.1 hG.1
  have h2 := KWFprime257.HSet_add_le hF.2 hG.2
  unfold NN; linarith

/-- Field-level homogeneity bound for `NN` (accepted 257 helpers). -/
theorem NN_smul_le (c : ℝ) {F : Point → St} (hF : BddAbove (VSet F) ∧ BddAbove (HSet F)) :
    NN (c • F) ≤ |c| * NN F := by
  have h1 := KWFprime257.VSet_smul_le c hF.1
  have h2 := KWFprime257.HSet_smul_le c hF.2
  unfold NN; rw [mul_add]; linarith

/-- (U3a) Triangle inequality of the literal formula. -/
theorem Nx_add_le (q r : KWXprimeU1.Xprime) : Nx (q + r) ≤ Nx q + Nx r := by
  obtain ⟨u, hu, huq, C, hC, hCu, hCi⟩ := wit q
  obtain ⟨v, hv, hvr, D, hD, hDv, hDi⟩ := wit r
  have huv : EqOn (u + v) (KWHmu396.Tq 0 0 (q + r).val) (KWMW268.Q0box 0) := by
    intro p hp
    rw [KWXprimeU1.Xprime_add_val, map_add, Pi.add_apply, Pi.add_apply, huq hp, hvr hp]
  rw [Nx_rep q u huq, Nx_rep r v hvr, Nx_rep (q + r) (u + v) huv]
  have hder : ∀ i : Fin 4, NN (KWXprimeU1.RhoD (u + v) i) ≤
      NN (KWXprimeU1.RhoD u i) + NN (KWXprimeU1.RhoD v i) := fun i => by
    rw [NN_congr (fun p hp => KWXprimeU1.RhoD_add hu hv i (KWXprimeU1.Q_sub_slab hp))]
    exact NN_add_le (bdd hC (hCi i)) (bdd hD (hDi i))
  have h0 := NN_add_le (bdd hC hCu) (bdd hD hDv)
  have hs : ∑ i : Fin 4, NN (KWXprimeU1.RhoD (u + v) i) ≤
      ∑ i : Fin 4, NN (KWXprimeU1.RhoD u i) + ∑ i : Fin 4, NN (KWXprimeU1.RhoD v i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ => hder i
  linarith

theorem Nx_smul_le (c : ℝ) (q : KWXprimeU1.Xprime) : Nx (c • q) ≤ |c| * Nx q := by
  obtain ⟨u, hu, huq, C, hC, hCu, hCi⟩ := wit q
  have hcu : EqOn (c • u) (KWHmu396.Tq 0 0 (c • q).val) (KWMW268.Q0box 0) := by
    intro p hp
    rw [KWXprimeU1.Xprime_smul_val, map_smul, Pi.smul_apply, Pi.smul_apply, huq hp]
  rw [Nx_rep q u huq, Nx_rep (c • q) (c • u) hcu]
  have hder : ∀ i : Fin 4, NN (KWXprimeU1.RhoD (c • u) i) ≤ |c| * NN (KWXprimeU1.RhoD u i) := fun i => by
    rw [NN_congr (fun p hp => KWXprimeU1.RhoD_smul c hu i (KWXprimeU1.Q_sub_slab hp))]
    exact NN_smul_le c (bdd hC (hCi i))
  have h0 := NN_smul_le c (bdd hC hCu)
  have hs : ∑ i : Fin 4, NN (KWXprimeU1.RhoD (c • u) i) ≤
      |c| * ∑ i : Fin 4, NN (KWXprimeU1.RhoD u i) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hder i
  rw [mul_add]; linarith

/-- (U3b) Absolute homogeneity of the literal formula (`c = 0` and negative `c` included). -/
theorem Nx_smul (c : ℝ) (q : KWXprimeU1.Xprime) : Nx (c • q) = |c| * Nx q := by
  refine le_antisymm (Nx_smul_le c q) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [abs_zero, zero_mul]; exact Nx_nonneg _
  · have h := Nx_smul_le c⁻¹ (c • q)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h
    have hc' : 0 < |c| := abs_pos.2 hc
    calc |c| * Nx q ≤ |c| * (|c|⁻¹ * Nx (c • q)) := mul_le_mul_of_nonneg_left h hc'.le
      _ = Nx (c • q) := by rw [← mul_assoc, mul_inv_cancel₀ hc'.ne', one_mul]

theorem Nx_zero : Nx (0 : KWXprimeU1.Xprime) = 0 := by
  have h := Nx_smul 0 (0 : KWXprimeU1.Xprime)
  rwa [zero_smul, abs_zero, zero_mul] at h

theorem Nx_neg (q : KWXprimeU1.Xprime) : Nx (-q) = Nx q := by
  rw [← neg_one_smul ℝ q, Nx_smul, abs_neg, abs_one, one_mul]

/-- The norm on `Xprime` is the literal formula `Nx`, by definition. -/
noncomputable instance instNormXprime : Norm KWXprimeU1.Xprime := ⟨Nx⟩

/-- The textbook normed-space axioms for `Nx` (separation is the accepted 292 `Nx_eq_zero`). -/
theorem Xprime_core : NormedSpace.Core ℝ KWXprimeU1.Xprime where
  norm_nonneg := Nx_nonneg
  norm_smul c x := by
    show Nx (c • x) = ‖c‖ * Nx x
    rw [Real.norm_eq_abs]; exact Nx_smul c x
  norm_triangle := Nx_add_le
  norm_eq_zero_iff x := ⟨Nx_eq_zero x, fun h => h ▸ Nx_zero⟩

/-- The installed normed group: distance, uniformity and topology all induced by `Nx`. -/
noncomputable instance instNormedAddCommGroupXprime : NormedAddCommGroup KWXprimeU1.Xprime :=
  NormedAddCommGroup.ofCore Xprime_core

noncomputable instance instNormedSpaceXprime : NormedSpace ℝ KWXprimeU1.Xprime :=
  NormedSpace.ofCore Xprime_core

/-- Formula theorem: the installed norm is the literal `Nx`. -/
theorem norm_eq (q : KWXprimeU1.Xprime) : ‖q‖ = KWXprimeCore292.Nx q := rfl

theorem dist_eq (q r : KWXprimeU1.Xprime) : dist q r = Nx (q - r) := rfl

/-! ### Consumer: uses exactly the installed instances and the five-field formula, no hypotheses. -/

/-- The installed norm unfolds to the contract-275 five-field formula on the canonical chart field. -/
theorem consumer_formula (q : KWXprimeU1.Xprime) :
    ‖q‖ = NN (KWHmu396.Tq 0 0 q.val) +
      ∑ i : Fin 4, NN (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 q.val) i) := rfl

/-- Generic normed-space API applied through the installed instances. -/
theorem consumer_api (c : ℝ) (q r : KWXprimeU1.Xprime) :
    ‖c • q + r‖ ≤ |c| * ‖q‖ + ‖r‖ ∧ (‖q‖ = 0 ↔ q = 0) ∧ dist q r = ‖q - r‖ := by
  refine ⟨?_, norm_eq_zero, dist_eq_norm q r⟩
  calc ‖c • q + r‖ ≤ ‖c • q‖ + ‖r‖ := norm_add_le _ _
    _ = |c| * ‖q‖ + ‖r‖ := by rw [norm_smul, Real.norm_eq_abs]

/-- Representative form of the installed norm, for any `XPred`-style witness on the cell (consumer of `Nx_rep`). -/
theorem norm_rep (q : KWXprimeU1.Xprime) (u : Point → St)
    (hu : EqOn u (KWHmu396.Tq 0 0 q.val) (KWMW268.Q0box 0)) :
    ‖q‖ = NN u + ∑ i : Fin 4, NN (KWXprimeU1.RhoD u i) := Nx_rep q u hu

/-! ### Controls (compiled). -/

/-- `c = 0`. -/
theorem control_c0 (q : KWXprimeU1.Xprime) : ‖(0 : ℝ) • q‖ = 0 := by
  rw [norm_eq, Nx_smul, abs_zero, zero_mul]

/-- `c = -2`, through the literal formula and through the installed `norm_smul`. -/
theorem control_cm2 (q : KWXprimeU1.Xprime) :
    Nx ((-2 : ℝ) • q) = 2 * Nx q ∧ ‖(-2 : ℝ) • q‖ = 2 * ‖q‖ := by
  refine ⟨?_, ?_⟩
  · rw [Nx_smul]; norm_num
  · rw [norm_smul]; norm_num

/-- Exact subtype norm ascription: the norm found by instance search on the literal subtype is `Nx`. -/
example (q : KWXprimeU1.Xprime) : (‖q‖ : ℝ) = @Norm.norm KWXprimeU1.Xprime instNormXprime q := rfl
example (q : KWXprimeU1.Xprime) :
    @Norm.norm KWXprimeU1.Xprime NormedAddCommGroup.toNorm q = KWXprimeCore292.Nx q := rfl

/-- No algebra diamond: the normed group and normed space carry U1's original `AddCommGroup` / `Module`. -/
example : (NormedAddCommGroup.toAddCommGroup : AddCommGroup KWXprimeU1.Xprime) =
    inferInstanceAs (AddCommGroup KWXprimeU1.XPredSub) := rfl
example : (NormedSpace.toModule : Module ℝ KWXprimeU1.Xprime) =
    inferInstanceAs (Module ℝ KWXprimeU1.XPredSub) := rfl

/-- No topology diamond: the only topology on `Xprime` is the one induced by the installed `Nx` metric. -/
example : (inferInstance : TopologicalSpace KWXprimeU1.Xprime) =
    (PseudoMetricSpace.toUniformSpace (α := KWXprimeU1.Xprime)).toTopologicalSpace := rfl

end KWXprimeNorm295
