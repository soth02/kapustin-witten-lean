import MWLitLprimeCLM775
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWFmu387 KWGraph545
open KWXprimeU1 (RhoD TraceBC RhoD_zero RhoD_add RhoD_smul TraceBC_zero TraceBC_add TraceBC_smul)
open Set
set_option autoImplicit false
noncomputable section
namespace Input3Period

def RhoBound (k : ℕ) (C : ℝ) (f : Point → St) : Prop :=
  (∀ p ∈ Q0box k, ‖f p‖ ≤ C) ∧
  (∀ p ∈ Q0box k, ∀ q ∈ Q0box k,
    dist p q ≤ p 3 / 2 →
    ‖f p - f q‖ ≤ C * (dist p q / p 3) ^ (1/3 : ℝ))

def FPred (k : ℕ) (q : Fper540 k 0) : Prop :=
  ∃ f : Point → St,
    ContinuousOn f Slab ∧ PeriodicInterior k f ∧
    Set.EqOn f (TVq k St (1/3) 0 q.val) (Q0box k) ∧
    ∃ C : ℝ, 0 ≤ C ∧ RhoBound k C (fun p => p 3 • f p)

def XPred (k : ℕ) (q : KWHmu396.HmuQ k 0) : Prop :=
  ∃ u : Point → KWFmu370.St,
    ContDiffOn Real 1 u KWMW272.Slab ∧
    KWGraph545.PeriodicInterior k u ∧
    EqOn u (KWHmu396.Tq k 0 q) (KWMW268.Q0box k) ∧
    (∃ C : Real, 0 ≤ C ∧ RhoBound k C u ∧
      ∀ i : Fin 4, RhoBound k C (RhoD u i)) ∧ TraceBC u

theorem RhoBound_congr {k : ℕ} {C : Real} {u v : Point → KWFmu370.St}
    (he : EqOn u v (KWMW268.Q0box k)) (hu : RhoBound k C u) :
    RhoBound k C v := by
  constructor
  · intro p hp; rw [← he hp]; exact hu.1 p hp
  · intro p hp q hq hd; rw [← he hp, ← he hq]; exact hu.2 p hp q hq hd

theorem RhoBound_zero {k : ℕ} : RhoBound k 0 (0 : Point → KWFmu370.St) := by
  constructor
  · intro p hp; simp
  · intro p hp q hq hd; simp

theorem RhoBound_add {k : ℕ} {C D : Real} {u v : Point → KWFmu370.St}
    (hu : RhoBound k C u) (hv : RhoBound k D v) :
    RhoBound k (C + D) (u + v) := by
  constructor
  · intro p hp; exact (norm_add_le _ _).trans (add_le_add (hu.1 p hp) (hv.1 p hp))
  · intro p hp q hq hd
    calc ‖(u + v) p - (u + v) q‖ = ‖(u p - u q) + (v p - v q)‖ := by
          congr 1; change u p + v p - (u q + v q) = _; abel
      _ ≤ ‖u p - u q‖ + ‖v p - v q‖ := norm_add_le _ _
      _ ≤ C * (dist p q / p 3) ^ (1/3 : Real) + D * (dist p q / p 3) ^ (1/3 : Real) :=
          add_le_add (hu.2 p hp q hq hd) (hv.2 p hp q hq hd)
      _ = (C + D) * (dist p q / p 3) ^ (1/3 : Real) := by ring

theorem RhoBound_smul {k : ℕ} (c : Real) {C : Real} {u : Point → KWFmu370.St}
    (hu : RhoBound k C u) : RhoBound k (|c| * C) (c • u) := by
  constructor
  · intro p hp; change ‖c • u p‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hu.1 p hp) (abs_nonneg c)
  · intro p hp q hq hd; change ‖c • u p - c • u q‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.2 p hp q hq hd) (abs_nonneg c)

theorem FPred_zero {k : ℕ} : FPred k 0 := by
  refine ⟨0, continuousOn_const, fun _ _ _ => rfl, ?_, 0, le_rfl, ?_, ?_⟩
  · intro p _; simp
  · intro p _; simp
  · intro p _ q _ _; simp

theorem FPred_add {k : ℕ} {q r : Fper540 k 0} (hq : FPred k q) (hr : FPred k r) : FPred k (q + r) := by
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

theorem FPred_smul {k : ℕ} (c : ℝ) {q : Fper540 k 0} (hq : FPred k q) : FPred k (c • q) := by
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

theorem XPred_zero {k : ℕ} : XPred k 0 := by
  refine ⟨0, contDiffOn_const, fun _ _ _ => rfl, ?_, ⟨0, le_rfl, RhoBound_zero, ?_⟩,
    TraceBC_zero⟩
  · intro p hp; simp
  · intro i; rw [RhoD_zero]; exact RhoBound_zero

theorem XPred_add {k : ℕ} {q r : KWHmu396.HmuQ k 0} (hq : XPred k q) (hr : XPred k r) :
    XPred k (q + r) := by
  obtain ⟨u, hu, hup, huq, ⟨C, hC, hCu, hCi⟩, htu⟩ := hq
  obtain ⟨v, hv, hvp, hvr, ⟨D, hD, hDv, hDi⟩, htv⟩ := hr
  refine ⟨u + v, hu.add hv, ?_, ?_,
    ⟨C + D, add_nonneg hC hD, RhoBound_add hCu hDv, ?_⟩, TraceBC_add htu htv⟩
  · intro p hp i; change u _ + v _ = u p + v p; rw [hup p hp i, hvp p hp i]
  · intro p hp; simp only [map_add, Pi.add_apply, huq hp, hvr hp]
  · intro i
    exact RhoBound_congr (fun p hp => (RhoD_add hu hv i hp.2).symm)
      (RhoBound_add (hCi i) (hDi i))

theorem XPred_smul {k : ℕ} (c : Real) {q : KWHmu396.HmuQ k 0} (hq : XPred k q) :
    XPred k (c • q) := by
  obtain ⟨u, hu, hup, huq, ⟨C, hC, hCu, hCi⟩, htu⟩ := hq
  refine ⟨c • u, hu.const_smul c, ?_, ?_,
    ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, RhoBound_smul c hCu, ?_⟩, TraceBC_smul c htu⟩
  · intro p hp i; change c • u _ = c • u p; rw [hup p hp i]
  · intro p hp; simp only [map_smul, Pi.smul_apply, huq hp]
  · intro i
    exact RhoBound_congr (fun p hp => (RhoD_smul c hu i hp.2).symm)
      (RhoBound_smul c (hCi i))


noncomputable def XS (k : ℕ) : Submodule ℝ (KWHmu396.HmuQ k 0) where
  carrier := {q | XPred k q}
  zero_mem' := XPred_zero
  add_mem' := XPred_add
  smul_mem' := XPred_smul

noncomputable def FS (k : ℕ) : Submodule ℝ (Fper540 k 0) where
  carrier := {q | FPred k q}
  zero_mem' := FPred_zero
  add_mem' := FPred_add
  smul_mem' := FPred_smul

abbrev X (k : ℕ) := (XS k : Type)
abbrev F (k : ℕ) := (FS k : Type)
abbrev Xchart (k : ℕ) (u : X k) := KWHmu396.Tq k 0 u.val
abbrev Fchart (k : ℕ) (q : F k) := TVq k St (1/3) 0 q.val.val

def VSet (k : ℕ) (F : Point → St) : Set ℝ := insert 0 {r | ∃ p ∈ Q0box k, r = ‖F p‖}

/-- The zero-adjoined H test set (scale-y Hoelder quotients, `0 < dist ≤ p 3 / 2`). -/
def HSet (k : ℕ) (F : Point → St) : Set ℝ :=
  insert 0 {r | ∃ p ∈ Q0box k, ∃ q ∈ Q0box k, 0 < dist p q ∧ dist p q ≤ p 3 / 2 ∧
    r = ‖F p - F q‖ / (dist p q / p 3) ^ (1/3 : ℝ)}

/-- `N = V + H`, each a real `sSup` with `0` adjoined. -/
noncomputable def NN (k : ℕ) (F : Point → St) : ℝ := sSup (VSet k F) + sSup (HSet k F)


noncomputable def Nx (k : ℕ) (u : X k) : ℝ := NN k (Xchart k u) + ∑ i : Fin 4, NN k (RhoD (Xchart k u) i)
noncomputable def Nf (k : ℕ) (q : F k) : ℝ := NN k (fun p => p 3 • Fchart k q p)

/-- The new predicates and numerical norms specialize definitionally at period six. -/
theorem zero_X (q : KWHmu396.HmuQ 0 0) : XPred 0 q ↔ KWXprimeU1.XPred q := Iff.rfl
theorem zero_F (q : Fper540 0 0) : FPred 0 q ↔ KWFprime255.FPred q := Iff.rfl
theorem zero_Nx (u : KWXprimeU1.Xprime) : Nx 0 ⟨u.val,u.property⟩ = KWXprimeCore292.Nx u := rfl
theorem zero_Nf (f : KWFprime255.Fprime) : Nf 0 ⟨f.val,f.property⟩ = KWFprime255.Nf f := rfl

end Input3Period
