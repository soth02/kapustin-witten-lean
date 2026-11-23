import Graph545
/-! Job fprime-core-255-2ca55a (MW-LIT-L3B-Y4-FPRIME-NORM-CORE-Lean).
At `(k, mu, gamma) = (0, 0, 1/3)`, period 6, scale `rho y = y`: the literal CONTRACT665 D1-D2 predicate `FPred`,
the literal subtype `Fprime = {q : Fper540 0 0 // FPred q}`, its submodule closure, and for the literal formula
`Nf q = N (p ↦ p 3 • TVq 0 St (1/3) 0 q)` (N = V + H, each a real `sSup` with `0` adjoined, H testing
`0 < dist p p' ≤ p 3 / 2`): (1) both test sets are `BddAbove`, (2) `Nf q = 0 → q = 0` through the quotient kernel
`Kq` (Quot387), (3) independence of every representative. No norm instance, no completeness. -/
noncomputable section
set_option linter.unusedSectionVars false

namespace KWFprime255
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWFmu387 KWGraph545

/-- CONTRACT665 D1 `RhoBound` at gamma = 1/3, on the open cell `Q0box 0`. -/
def RhoBound (C : ℝ) (f : Point → St) : Prop :=
  (∀ p ∈ Q0box 0, ‖f p‖ ≤ C) ∧
  (∀ p ∈ Q0box 0, ∀ q ∈ Q0box 0,
    dist p q ≤ p 3 / 2 →
    ‖f p - f q‖ ≤ C * (dist p q / p 3) ^ (1/3 : ℝ))

/-- CONTRACT665 D2 `FPred`, verbatim (with `q.val` the underlying `Fraw540 0 0 = FmuQ` class). -/
def FPred (q : Fper540 0 0) : Prop :=
  ∃ f : Point → St,
    ContinuousOn f Slab ∧ PeriodicInterior 0 f ∧
    Set.EqOn f (TVq 0 St (1/3) 0 q.val) (Q0box 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ RhoBound C (fun p => p 3 • f p)

theorem FPred_zero : FPred 0 := by
  refine ⟨0, continuousOn_const, fun _ _ _ => rfl, ?_, 0, le_rfl, ?_, ?_⟩
  · intro p _; simp
  · intro p _; simp
  · intro p _ q _ _; simp

theorem FPred_add {q r : Fper540 0 0} (hq : FPred q) (hr : FPred r) : FPred (q + r) := by
  obtain ⟨f, hf, hfp, hfq, C, hC, hC1, hC2⟩ := hq
  obtain ⟨g, hg, hgp, hgr, D, hD, hD1, hD2⟩ := hr
  refine ⟨f + g, hf.add hg, ?_, ?_, C + D, add_nonneg hC hD, ?_, ?_⟩
  · intro p hp i
    change f _ + g _ = f p + g p
    rw [hfp p hp i, hgp p hp i]
  · intro p hp
    simp only [Submodule.coe_add, map_add, Pi.add_apply, hfq hp, hgr hp]
  · intro p hp
    have h1 := hC1 p hp; have h2 := hD1 p hp
    simp only [Pi.add_apply, smul_add] at *
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  · intro p hp q hq hd
    have h1 := hC2 p hp q hq hd; have h2 := hD2 p hp q hq hd
    simp only [Pi.add_apply, smul_add] at *
    calc ‖p 3 • f p + p 3 • g p - (q 3 • f q + q 3 • g q)‖
        = ‖(p 3 • f p - q 3 • f q) + (p 3 • g p - q 3 • g q)‖ := by congr 1; abel
      _ ≤ ‖p 3 • f p - q 3 • f q‖ + ‖p 3 • g p - q 3 • g q‖ := norm_add_le _ _
      _ ≤ C * (dist p q / p 3) ^ (1/3 : ℝ) + D * (dist p q / p 3) ^ (1/3 : ℝ) := add_le_add h1 h2
      _ = (C + D) * (dist p q / p 3) ^ (1/3 : ℝ) := by ring

theorem FPred_smul (c : ℝ) {q : Fper540 0 0} (hq : FPred q) : FPred (c • q) := by
  obtain ⟨f, hf, hfp, hfq, C, hC, hC1, hC2⟩ := hq
  refine ⟨c • f, hf.const_smul c, ?_, ?_, |c| * C, mul_nonneg (abs_nonneg c) hC, ?_, ?_⟩
  · intro p hp i
    change c • f _ = c • f p
    rw [hfp p hp i]
  · intro p hp
    simp only [Submodule.coe_smul, map_smul, Pi.smul_apply, hfq hp]
  · intro p hp
    have h1 := hC1 p hp
    simp only [Pi.smul_apply] at *
    rw [smul_comm, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
  · intro p hp q hq hd
    have h1 := hC2 p hp q hq hd
    simp only [Pi.smul_apply] at *
    rw [smul_comm (p 3), smul_comm (q 3), ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

/-- FPred is a real submodule of `Fper540 0 0` (703 (a), closure clause). -/
noncomputable def FPredSub : Submodule ℝ (Fper540 0 0) where
  carrier := {q | FPred q}
  zero_mem' := FPred_zero
  add_mem' := FPred_add
  smul_mem' := FPred_smul

/-- The literal subtype of CONTRACT665 D2. -/
def Fprime : Type := {q : Fper540 0 0 // FPred q}

/-- Vector-space structure transported from `FPredSub` (whose coercion type is definitionally this subtype).
Only `AddCommGroup` and `Module ℝ`; no norm is installed. -/
noncomputable instance : AddCommGroup Fprime := inferInstanceAs (AddCommGroup FPredSub)
noncomputable instance : Module ℝ Fprime := inferInstanceAs (Module ℝ FPredSub)

theorem Fprime_zero_val : (0 : Fprime).val = 0 := rfl
theorem Fprime_add_val (q r : Fprime) : (q + r).val = q.val + r.val := rfl
theorem Fprime_smul_val (c : ℝ) (q : Fprime) : (c • q).val = c • q.val := rfl

/-- The zero-adjoined V test set (sup of the value on the open cell). -/
def VSet (F : Point → St) : Set ℝ := insert 0 {r | ∃ p ∈ Q0box 0, r = ‖F p‖}

/-- The zero-adjoined H test set (scale-y Hoelder quotients, `0 < dist ≤ p 3 / 2`). -/
def HSet (F : Point → St) : Set ℝ :=
  insert 0 {r | ∃ p ∈ Q0box 0, ∃ q ∈ Q0box 0, 0 < dist p q ∧ dist p q ≤ p 3 / 2 ∧
    r = ‖F p - F q‖ / (dist p q / p 3) ^ (1/3 : ℝ)}

/-- `N = V + H`, each a real `sSup` with `0` adjoined. -/
noncomputable def NN (F : Point → St) : ℝ := sSup (VSet F) + sSup (HSet F)

/-- The scale-y field of a class: `p ↦ p 3 • TVq 0 St (1/3) 0 q.val.val p` (canonical descended chart map). -/
noncomputable def yField (q : Fprime) : Point → St := fun p => p 3 • TVq 0 St (1/3) 0 q.val.val p

/-- The literal Fprime norm formula. -/
noncomputable def Nf (q : Fprime) : ℝ := NN (yField q)

theorem pos3 {p : Point} (hp : p ∈ Q0box 0) : 0 < p 3 := hp.2.1

/-- A RhoBound for the literal field, transported from any FPred witness (the EqOn clause). -/
theorem rho_yField (q : Fprime) : ∃ C : ℝ, 0 ≤ C ∧ RhoBound C (yField q) := by
  obtain ⟨f, -, -, hfq, C, hC, h1, h2⟩ := q.2
  refine ⟨C, hC, fun p hp => ?_, fun p hp p' hp' hd => ?_⟩
  · have := h1 p hp; simp only [yField, ← hfq hp] at *; exact this
  · have := h2 p hp p' hp' hd; simp only [yField, ← hfq hp, ← hfq hp'] at *; exact this

theorem VSet_bdd {C : ℝ} (hC : 0 ≤ C) {F : Point → St} (h : RhoBound C F) : BddAbove (VSet F) := by
  refine ⟨C, ?_⟩
  rintro r (rfl | ⟨p, hp, rfl⟩)
  · exact hC
  · exact h.1 p hp

theorem HSet_bdd {C : ℝ} (hC : 0 ≤ C) {F : Point → St} (h : RhoBound C F) : BddAbove (HSet F) := by
  refine ⟨C, ?_⟩
  rintro r (rfl | ⟨p, hp, p', hp', hd0, hd, rfl⟩)
  · exact hC
  · have hpos : 0 < (dist p p' / p 3) ^ (1/3 : ℝ) :=
      Real.rpow_pos_of_pos (div_pos hd0 (pos3 hp)) _
    exact div_le_of_le_mul₀ hpos.le hC (h.2 p hp p' hp' hd)

/-- (1) Finiteness: both zero-adjoined test sets of the literal formula are bounded above. -/
theorem Nf_bdd (q : Fprime) : BddAbove (VSet (yField q)) ∧ BddAbove (HSet (yField q)) := by
  obtain ⟨C, hC, h⟩ := rho_yField q
  exact ⟨VSet_bdd hC h, HSet_bdd hC h⟩

theorem sSup_VSet_nonneg {F : Point → St} (hb : BddAbove (VSet F)) : 0 ≤ sSup (VSet F) :=
  le_csSup hb (Set.mem_insert _ _)

theorem sSup_HSet_nonneg {F : Point → St} (hb : BddAbove (HSet F)) : 0 ≤ sSup (HSet F) :=
  le_csSup hb (Set.mem_insert _ _)

theorem Nf_nonneg (q : Fprime) : 0 ≤ Nf q :=
  add_nonneg (sSup_VSet_nonneg (Nf_bdd q).1) (sSup_HSet_nonneg (Nf_bdd q).2)

/-- Chart-zero implies quotient-zero, through the actual kernel `Kq` (Quot387 `mkQ'_eq_zero`)
and the off-cell vanishing of `TV` (Carriers268 `TV_off`). -/
theorem FmuQ_eq_zero_of_chart (x : FmuQ 0 St (1/3) 0)
    (h : ∀ p ∈ Q0box 0, TVq 0 St (1/3) 0 x p = 0) : x = 0 := by
  obtain ⟨g, rfl⟩ := mkQ'_surj x
  rw [mkQ'_eq_zero]
  funext p
  rw [← TVq_mk]
  by_cases hp : p ∈ Q0box 0
  · exact h p hp
  · rw [TVq_mk]; exact TV_off 0 _ hp

/-- (2) Separation: `Nf q = 0 → q = 0`. -/
theorem Nf_eq_zero (q : Fprime) (h : Nf q = 0) : q = 0 := by
  have hb := Nf_bdd q
  have hV0 : sSup (VSet (yField q)) = 0 := by
    have := sSup_VSet_nonneg hb.1; have := sSup_HSet_nonneg hb.2
    unfold Nf NN at h; linarith
  have hchart : ∀ p ∈ Q0box 0, TVq 0 St (1/3) 0 q.val.val p = 0 := by
    intro p hp
    have hle : ‖yField q p‖ ≤ 0 := hV0 ▸ le_csSup hb.1 (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)
    have hz : p 3 • TVq 0 St (1/3) 0 q.val.val p = 0 := norm_le_zero_iff.1 hle
    exact (smul_eq_zero.1 hz).resolve_left (pos3 hp).ne'
  have h0 : q.val.val = 0 := FmuQ_eq_zero_of_chart _ hchart
  exact Subtype.ext (Subtype.ext h0)

/-- `NN` only reads values on the open cell. -/
theorem NN_congr {F G : Point → St} (h : Set.EqOn F G (Q0box 0)) : NN F = NN G := by
  have hV : VSet F = VSet G := by
    ext r; simp only [VSet, Set.mem_insert_iff, Set.mem_setOf_eq]
    constructor
    · rintro (h0 | ⟨p, hp, rfl⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨p, hp, by rw [h hp]⟩
    · rintro (h0 | ⟨p, hp, rfl⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨p, hp, by rw [h hp]⟩
  have hH : HSet F = HSet G := by
    ext r; simp only [HSet, Set.mem_insert_iff, Set.mem_setOf_eq]
    constructor
    · rintro (h0 | ⟨p, hp, p', hp', h1, h2, rfl⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨p, hp, p', hp', h1, h2, by rw [h hp, h hp']⟩
    · rintro (h0 | ⟨p, hp, p', hp', h1, h2, rfl⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨p, hp, p', hp', h1, h2, by rw [h hp, h hp']⟩
  unfold NN; rw [hV, hH]

/-- (3a) Independence of the FPred witness: every interior representative `f` gives the same value. -/
theorem Nf_witness_indep (q : Fprime) (f : Point → St)
    (hf : Set.EqOn f (TVq 0 St (1/3) 0 q.val.val) (Q0box 0)) :
    Nf q = NN (fun p => p 3 • f p) := by
  unfold Nf; apply NN_congr; intro p hp; simp only [yField, hf hp]

/-- (3b) Independence of the quotient representative: every `g : FmuSub` with class `q.val.val` gives the same value. -/
theorem Nf_rep_indep (q : Fprime) (g : FmuSub 0 St (1/3) 0) (hg : mkQ' 0 St (1/3) 0 g = q.val.val) :
    Nf q = NN (fun p => p 3 • TV 0 St g p) := by
  unfold Nf yField; rw [← hg]; rfl

end KWFprime255
