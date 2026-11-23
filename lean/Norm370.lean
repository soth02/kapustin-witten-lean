import Fmu370
/-! Job 370 (b): sup + Hoelder-quotient functionals on the cube-local recipe; axioms on the carriers. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology
set_option linter.unusedSectionVars false

namespace KWFmu370
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Admissible pairs of the 268 Hoelder clause (Carriers268.lean:112). -/
def PairS (k : ℕ) : Set (Point × Point) :=
  {x | x.1 ∈ Q0box k ∧ x.2 ∈ Q0box k ∧ dist x.1 x.2 ≤ rS (x.1 3) / 2}

/-- Sup of the weighted value over the chart cube. -/
noncomputable def supQ (k : ℕ) (F : Point → E) : ℝ := ⨆ p : Q0box k, ‖F p‖

/-- Scaled Hoelder quotient over admissible pairs. -/
noncomputable def holQ (k : ℕ) (gamma : ℝ) (F : Point → E) : ℝ :=
  ⨆ x : PairS k, ‖F x.1.1 - F x.1.2‖ / (dist x.1.1 x.1.2 / rS (x.1.1 3)) ^ gamma

/-- `C_0^(0,gamma)` functional: sup plus Hoelder quotient. -/
noncomputable def c0Norm (k : ℕ) (gamma : ℝ) (F : Point → E) : ℝ := supQ k F + holQ k gamma F

/-- (b) the norm functional on `F_mu`. -/
noncomputable def fmuNorm (k : ℕ) (gamma mu : ℝ) (f : MPt k → E) : ℝ := c0Norm k gamma (wt k mu f)

theorem supQ_nonneg (k : ℕ) (F : Point → E) : 0 ≤ supQ k F := Real.iSup_nonneg fun _ => norm_nonneg _

theorem hq_nonneg (k : ℕ) (gamma : ℝ) (F : Point → E) (x : PairS k) :
    0 ≤ ‖F x.1.1 - F x.1.2‖ / (dist x.1.1 x.1.2 / rS (x.1.1 3)) ^ gamma := by
  have hr : 0 < rS (x.1.1 3) := rS_pos x.2.1.2.1 x.2.1.2.2
  exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (div_nonneg dist_nonneg hr.le) _)

theorem holQ_nonneg (k : ℕ) (gamma : ℝ) (F : Point → E) : 0 ≤ holQ k gamma F :=
  Real.iSup_nonneg (hq_nonneg k gamma F)

theorem c0Norm_nonneg (k : ℕ) (gamma : ℝ) (F : Point → E) : 0 ≤ c0Norm k gamma F :=
  add_nonneg (supQ_nonneg k F) (holQ_nonneg k gamma F)

theorem supQ_le {k : ℕ} {gamma C : ℝ} {F : Point → E} (hC : 0 ≤ C) (h : C0Bound k gamma C F) :
    supQ k F ≤ C := Real.iSup_le (fun p => h.1 p p.2) hC

theorem hq_le {k : ℕ} {gamma C : ℝ} {F : Point → E} (hC : 0 ≤ C) (h : C0Bound k gamma C F) (x : PairS k) :
    ‖F x.1.1 - F x.1.2‖ / (dist x.1.1 x.1.2 / rS (x.1.1 3)) ^ gamma ≤ C := by
  have hr : 0 < rS (x.1.1 3) := rS_pos x.2.1.2.1 x.2.1.2.2
  exact div_le_of_le_mul₀ (Real.rpow_nonneg (div_nonneg dist_nonneg hr.le) _) hC
    (h.2 _ x.2.1 _ x.2.2.1 x.2.2.2)

theorem holQ_le {k : ℕ} {gamma C : ℝ} {F : Point → E} (hC : 0 ≤ C) (h : C0Bound k gamma C F) :
    holQ k gamma F ≤ C := Real.iSup_le (hq_le hC h) hC

theorem supQ_bdd {k : ℕ} {gamma C : ℝ} {F : Point → E} (h : C0Bound k gamma C F) :
    BddAbove (range fun p : Q0box k => ‖F p‖) := ⟨C, by rintro _ ⟨p, rfl⟩; exact h.1 p p.2⟩

theorem holQ_bdd {k : ℕ} {gamma C : ℝ} {F : Point → E} (hC : 0 ≤ C) (h : C0Bound k gamma C F) :
    BddAbove (range fun x : PairS k => ‖F x.1.1 - F x.1.2‖ / (dist x.1.1 x.1.2 / rS (x.1.1 3)) ^ gamma) :=
  ⟨C, by rintro _ ⟨x, rfl⟩; exact hq_le hC h x⟩

/-- Closure of the 268 recipe under addition. -/
theorem C0Bound_add {k : ℕ} {gamma C D : ℝ} {F G : Point → E} (hF : C0Bound k gamma C F)
    (hG : C0Bound k gamma D G) : C0Bound k gamma (C + D) (F + G) := by
  refine ⟨fun p hp => (norm_add_le _ _).trans (add_le_add (hF.1 p hp) (hG.1 p hp)), fun p hp q hq hpq => ?_⟩
  have e : (F + G) p - (F + G) q = (F p - F q) + (G p - G q) := by simp only [Pi.add_apply]; abel
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hF.2 p hp q hq hpq) (hG.2 p hp q hq hpq))

/-- Closure of the 268 recipe under scalars. -/
theorem C0Bound_smul {k : ℕ} {gamma C : ℝ} {F : Point → E} (c : ℝ) (hF : C0Bound k gamma C F) :
    C0Bound k gamma (|c| * C) (c • F) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hF.1 p hp) (abs_nonneg c)
  · simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF.2 p hp q hq hpq) (abs_nonneg c)

theorem C0Bound_zero (k : ℕ) (gamma : ℝ) : C0Bound k gamma 0 (0 : Point → E) := by
  refine ⟨fun p _ => by simp, fun p _ q _ _ => by simp⟩

/-- Triangle inequality of the functional on bounded pairs. -/
theorem c0Norm_add {k : ℕ} {gamma C D : ℝ} {F G : Point → E} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hF : C0Bound k gamma C F) (hG : C0Bound k gamma D G) :
    c0Norm k gamma (F + G) ≤ c0Norm k gamma F + c0Norm k gamma G := by
  have s : supQ k (F + G) ≤ supQ k F + supQ k G :=
    Real.iSup_le (fun p => (norm_add_le _ _).trans
      (add_le_add (le_ciSup (supQ_bdd hF) p) (le_ciSup (supQ_bdd hG) p)))
      (add_nonneg (supQ_nonneg k F) (supQ_nonneg k G))
  have h : holQ k gamma (F + G) ≤ holQ k gamma F + holQ k gamma G := by
    refine Real.iSup_le (fun x => ?_) (add_nonneg (holQ_nonneg k gamma F) (holQ_nonneg k gamma G))
    have hr : 0 < rS (x.1.1 3) := rS_pos x.2.1.2.1 x.2.1.2.2
    have ht : 0 ≤ (dist x.1.1 x.1.2 / rS (x.1.1 3)) ^ gamma :=
      Real.rpow_nonneg (div_nonneg dist_nonneg hr.le) _
    have e : (F + G) x.1.1 - (F + G) x.1.2 = (F x.1.1 - F x.1.2) + (G x.1.1 - G x.1.2) := by
      simp only [Pi.add_apply]; abel
    rw [e]
    calc ‖(F x.1.1 - F x.1.2) + (G x.1.1 - G x.1.2)‖ / (dist x.1.1 x.1.2 / rS (x.1.1 3)) ^ gamma
        ≤ (‖F x.1.1 - F x.1.2‖ + ‖G x.1.1 - G x.1.2‖) / (dist x.1.1 x.1.2 / rS (x.1.1 3)) ^ gamma :=
          div_le_div_of_nonneg_right (norm_add_le _ _) ht
      _ = _ := add_div _ _ _
      _ ≤ holQ k gamma F + holQ k gamma G :=
          add_le_add (le_ciSup (holQ_bdd hC hF) x) (le_ciSup (holQ_bdd hD hG) x)
  unfold c0Norm; linarith

/-- Absolute homogeneity of the functional (no carrier hypothesis needed). -/
theorem c0Norm_smul (k : ℕ) (gamma c : ℝ) (F : Point → E) :
    c0Norm k gamma (c • F) = |c| * c0Norm k gamma F := by
  have s : supQ k (c • F) = |c| * supQ k F := by
    unfold supQ; rw [Real.mul_iSup_of_nonneg (abs_nonneg c)]
    congr 1; funext p; simp [norm_smul]
  have h : holQ k gamma (c • F) = |c| * holQ k gamma F := by
    unfold holQ; rw [Real.mul_iSup_of_nonneg (abs_nonneg c)]
    congr 1; funext x; simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_div_assoc]
  unfold c0Norm; rw [s, h, mul_add]

theorem c0Norm_zero (k : ℕ) (gamma : ℝ) : c0Norm k gamma (0 : Point → E) = 0 := by
  have := c0Norm_smul k gamma 0 (0 : Point → E); simpa using this

/-- Definiteness on the chart cube: zero functional iff zero weighted field on `Q0box`. -/
theorem c0Norm_eq_zero {k : ℕ} {gamma C : ℝ} {F : Point → E} (hC : 0 ≤ C) (hF : C0Bound k gamma C F) :
    c0Norm k gamma F = 0 ↔ ∀ p ∈ Q0box k, F p = 0 := by
  constructor
  · intro h p hp
    have hs : supQ k F ≤ 0 := by have := holQ_nonneg k gamma F; unfold c0Norm at h; linarith
    exact norm_le_zero_iff.1 ((le_ciSup (supQ_bdd hF) ⟨p, hp⟩).trans hs)
  · intro h
    have s : supQ k F = 0 := by unfold supQ; simp [h _ (Subtype.prop _)]
    have hh : holQ k gamma F = 0 := by
      unfold holQ
      have e : (fun x : PairS k => ‖F x.1.1 - F x.1.2‖ / (dist x.1.1 x.1.2 / rS (x.1.1 3)) ^ gamma) =
          fun _ => 0 := by
        funext x; rw [h _ x.2.1, h _ x.2.2.1]; simp
      rw [e]; exact Real.iSup_const_zero
    unfold c0Norm; rw [s, hh, add_zero]

/-! ### The carrier `F_mu`: linearity of `wt`, submodule, norm axioms. -/

theorem wt_add (k : ℕ) (mu : ℝ) (f g : MPt k → E) : wt k mu (f + g) = wt k mu f + wt k mu g := by
  funext p; simp only [wt, map_add, Pi.add_apply, smul_add]

theorem wt_smul (k : ℕ) (mu c : ℝ) (f : MPt k → E) : wt k mu (c • f) = c • wt k mu f := by
  funext p; simp only [wt, map_smul, Pi.smul_apply]; rw [smul_comm]

theorem wt_zero (k : ℕ) (mu : ℝ) : wt k mu (0 : MPt k → E) = 0 := by
  funext p; simp [wt]

/-- `F_mu` is a real vector subspace. -/
noncomputable def FmuSub (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (gamma mu : ℝ) :
    Submodule ℝ (MPt k → E) where
  carrier := FmuG k E gamma mu
  add_mem' := by
    rintro f g ⟨C, hC, hf⟩ ⟨D, hD, hg⟩
    exact ⟨C + D, add_nonneg hC hD, by rw [wt_add]; exact C0Bound_add hf hg⟩
  zero_mem' := ⟨0, le_rfl, by rw [wt_zero]; exact C0Bound_zero k gamma⟩
  smul_mem' := by
    rintro c f ⟨C, hC, hf⟩
    exact ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, by rw [wt_smul]; exact C0Bound_smul c hf⟩

theorem fmuNorm_nonneg (k : ℕ) (gamma mu : ℝ) (f : MPt k → E) : 0 ≤ fmuNorm k gamma mu f :=
  c0Norm_nonneg k gamma _

theorem fmuNorm_zero (k : ℕ) (gamma mu : ℝ) : fmuNorm k gamma mu (0 : MPt k → E) = 0 := by
  unfold fmuNorm; rw [wt_zero]; exact c0Norm_zero k gamma

theorem fmuNorm_smul (k : ℕ) (gamma mu c : ℝ) (f : MPt k → E) :
    fmuNorm k gamma mu (c • f) = |c| * fmuNorm k gamma mu f := by
  unfold fmuNorm; rw [wt_smul]; exact c0Norm_smul k gamma c _

theorem fmuNorm_add {k : ℕ} {gamma mu : ℝ} {f g : MPt k → E} (hf : f ∈ FmuG k E gamma mu)
    (hg : g ∈ FmuG k E gamma mu) : fmuNorm k gamma mu (f + g) ≤ fmuNorm k gamma mu f + fmuNorm k gamma mu g := by
  obtain ⟨C, hC, hf⟩ := hf; obtain ⟨D, hD, hg⟩ := hg
  unfold fmuNorm; rw [wt_add]; exact c0Norm_add hC hD hf hg

/-- Definiteness, exact form: on the carrier, the functional vanishes iff the chart realization `T f` does. -/
theorem fmuNorm_eq_zero {k : ℕ} {gamma mu : ℝ} {f : MPt k → E} (hf : f ∈ FmuG k E gamma mu) :
    fmuNorm k gamma mu f = 0 ↔ TV k E f = 0 := by
  obtain ⟨C, hC, hb⟩ := hf
  unfold fmuNorm; rw [c0Norm_eq_zero hC hb]
  constructor
  · intro h; funext p
    by_cases hp : p ∈ Q0box k
    · have e := h p hp
      have hr : 0 < rS (p 3) := rS_pos hp.2.1 hp.2.2
      simp only [wt] at e
      exact (smul_eq_zero.1 e).resolve_left (Real.rpow_pos_of_pos hr _).ne'
    · exact TV_off k f hp
  · intro h p _; simp [wt, h]

end KWFmu370
