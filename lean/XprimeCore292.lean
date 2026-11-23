import XprimeU1
import SeamOpen286

/-! Job xprime-core-292-5d94bc (MW-LIT-L3B-Y4-XPRIME-NORM-CORE-Lean), contract 275 U2.
On the literal subtype `KWXprimeU1.Xprime` (k = mu = 0, gamma = 1/3, period 6, rho(y) = y) and the literal
five-field formula `Nx` of contract 275 section 2: (1) boundedness of the zero-adjoined V/H test sets of the value
field and of all four `RhoD` fields, (2) `0 ≤ Nx q`, (3) `Nx q = 0 → q = 0`, (4) the EqOn representative formula and
its raw `HmuSub` corollary. Every bound is transported from the `XPred` membership witness through local fderiv
congruence on the open cell `Q0box 0`; nothing about the zero extension off the cell is used. No norm, metric or
`NormedSpace` is installed (that is U3). -/
noncomputable section
set_option autoImplicit false

namespace KWXprimeCore292
open Set Filter
open scoped Topology
open KWTargetPerturbation

/-- Contract 275 section 2, verbatim: the literal five-field formula. -/
noncomputable def Nx (q : KWXprimeU1.Xprime) : ℝ :=
  KWFprime255.NN (KWHmu396.Tq 0 0 q.val) +
    ∑ i : Fin 4, KWFprime255.NN (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 q.val) i)

/-- Local fderiv congruence on the open cell: agreement on `Q0box 0` gives agreement of every `RhoD` field there.
Uses only openness of `Q0box 0` (`KWMW268Open286.Q0box_open`), never regularity off the cell. -/
theorem RhoD_congr {u v : Point → KWFmu370.St} (h : EqOn u v (KWMW268.Q0box 0)) (i : Fin 4) :
    EqOn (KWXprimeU1.RhoD u i) (KWXprimeU1.RhoD v i) (KWMW268.Q0box 0) := by
  intro p hp
  have hev : u =ᶠ[𝓝 p] v :=
    Filter.eventuallyEq_of_mem ((KWMW268Open286.Q0box_open 0).mem_nhds hp) h
  simp only [KWXprimeU1.RhoD, hev.fderiv_eq]

/-- The membership witness transported to the canonical chart field and its four `RhoD` fields. -/
theorem rho_val (q : KWXprimeU1.Xprime) :
    ∃ C : ℝ, 0 ≤ C ∧ KWFprime255.RhoBound C (KWHmu396.Tq 0 0 q.val) ∧
      ∀ i : Fin 4, KWFprime255.RhoBound C (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 q.val) i) := by
  obtain ⟨u, -, -, huq, ⟨C, hC, hCu, hCi⟩, -⟩ := q.property
  exact ⟨C, hC, KWXprimeU1.RhoBound_congr huq hCu,
    fun i => KWXprimeU1.RhoBound_congr (RhoD_congr huq i) (hCi i)⟩

/-- (1) Finiteness of the value test sets. -/
theorem val_bdd (q : KWXprimeU1.Xprime) :
    BddAbove (KWFprime255.VSet (KWHmu396.Tq 0 0 q.val)) ∧
      BddAbove (KWFprime255.HSet (KWHmu396.Tq 0 0 q.val)) := by
  obtain ⟨C, hC, h0, -⟩ := rho_val q
  exact ⟨KWFprime255.VSet_bdd hC h0, KWFprime255.HSet_bdd hC h0⟩

/-- (1) Finiteness of the derivative test sets, for every `i : Fin 4`. -/
theorem der_bdd (q : KWXprimeU1.Xprime) (i : Fin 4) :
    BddAbove (KWFprime255.VSet (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 q.val) i)) ∧
      BddAbove (KWFprime255.HSet (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 q.val) i)) := by
  obtain ⟨C, hC, -, hi⟩ := rho_val q
  exact ⟨KWFprime255.VSet_bdd hC (hi i), KWFprime255.HSet_bdd hC (hi i)⟩

theorem NN_nonneg_of_bdd {F : Point → KWFmu370.St}
    (h : BddAbove (KWFprime255.VSet F) ∧ BddAbove (KWFprime255.HSet F)) : 0 ≤ KWFprime255.NN F :=
  add_nonneg (KWFprime255.sSup_VSet_nonneg h.1) (KWFprime255.sSup_HSet_nonneg h.2)

/-- (2) Nonnegativity. -/
theorem Nx_nonneg (q : KWXprimeU1.Xprime) : 0 ≤ Nx q :=
  add_nonneg (NN_nonneg_of_bdd (val_bdd q))
    (Finset.sum_nonneg fun i _ => NN_nonneg_of_bdd (der_bdd q i))

/-- (3) Separation; only the value component is used. -/
theorem Nx_eq_zero (q : KWXprimeU1.Xprime) (h : Nx q = 0) : q = 0 := by
  have hb := val_bdd q
  have hsum : 0 ≤ ∑ i : Fin 4, KWFprime255.NN (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 q.val) i) :=
    Finset.sum_nonneg fun i _ => NN_nonneg_of_bdd (der_bdd q i)
  have hN : KWFprime255.NN (KWHmu396.Tq 0 0 q.val) = 0 := by
    have := NN_nonneg_of_bdd hb
    unfold Nx at h; linarith
  have hV0 : sSup (KWFprime255.VSet (KWHmu396.Tq 0 0 q.val)) = 0 := by
    have := KWFprime255.sSup_VSet_nonneg hb.1; have := KWFprime255.sSup_HSet_nonneg hb.2
    unfold KWFprime255.NN at hN; linarith
  have hchart : ∀ p ∈ KWMW268.Q0box 0, KWHmu396.Tq 0 0 q.val p = 0 := by
    intro p hp
    have hle : ‖KWHmu396.Tq 0 0 q.val p‖ ≤ sSup (KWFprime255.VSet (KWHmu396.Tq 0 0 q.val)) :=
      le_csSup hb.1 (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)
    rw [hV0] at hle
    exact norm_le_zero_iff.1 hle
  obtain ⟨v, hv⟩ := KWHmu396.mkH_surj q.val
  have hT : KWMW268.T268 0 v = 0 := by
    funext p
    by_cases hp : p ∈ KWMW268.Q0box 0
    · rw [← KWHmu396.Tq_mk, hv]; exact hchart p hp
    · exact KWMW268.TV_off 0 _ hp
  exact Subtype.ext (hv ▸ (KWHmu396.mkH_eq_zero v).2 hT)

/-- (4) Representative independence: any field agreeing with the canonical chart field on the open cell. -/
theorem Nx_rep (q : KWXprimeU1.Xprime) (u : Point → KWFmu370.St)
    (hu : EqOn u (KWHmu396.Tq 0 0 q.val) (KWMW268.Q0box 0)) :
    Nx q = KWFprime255.NN u + ∑ i : Fin 4, KWFprime255.NN (KWXprimeU1.RhoD u i) := by
  unfold Nx
  rw [KWFprime255.NN_congr hu.symm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => KWFprime255.NN_congr (RhoD_congr hu i).symm

/-- (4') Raw-representative corollary: substitute `T268 0 v` for any `v : HmuSub 0 0` in the class `q.val`. -/
theorem Nx_raw (q : KWXprimeU1.Xprime) (v : KWHmu396.HmuSub 0 0) (hv : KWHmu396.mkH 0 0 v = q.val) :
    Nx q = KWFprime255.NN (KWMW268.T268 0 v) +
      ∑ i : Fin 4, KWFprime255.NN (KWXprimeU1.RhoD (KWMW268.T268 0 v) i) := by
  unfold Nx; rw [← hv, KWHmu396.Tq_mk]

end KWXprimeCore292
