import FprimeCore255
/-! Job fprime-norm-257-82870a (MW-LIT-L3B-Y4-FPRIME-NORM-INSTALL-Lean).
On the accepted 255 core (`KWFprime255`, imported, not reproved): (R1) the triangle inequality and absolute
homogeneity of the literal formula `Nf`, and the `NormedAddCommGroup` / `NormedSpace ℝ` structure on the literal
subtype `Fprime` whose `norm` is `Nf` by definition (`NormedAddCommGroup.ofCore`, so the topology is the one
induced by `Nf`; `Fprime` is a plain `def`, so no `Fper540` subtype norm is reachable by instance search).
No completeness. -/
noncomputable section
set_option linter.unusedSectionVars false

namespace KWFprime257
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWFmu387 KWGraph545 KWFprime255

/-- The scale-y field is additive in the class. -/
theorem yField_add (q r : Fprime) : yField (q + r) = yField q + yField r := by
  funext p
  simp only [yField, Fprime_add_val, Submodule.coe_add, map_add, Pi.add_apply, smul_add]

/-- The scale-y field is homogeneous in the class. -/
theorem yField_smul (c : ℝ) (q : Fprime) : yField (c • q) = c • yField q := by
  funext p
  simp only [yField, Fprime_smul_val, Submodule.coe_smul, map_smul, Pi.smul_apply]
  exact smul_comm _ _ _

theorem VSet_add_le {F G : Point → St} (hF : BddAbove (VSet F)) (hG : BddAbove (VSet G)) :
    sSup (VSet (F + G)) ≤ sSup (VSet F) + sSup (VSet G) := by
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro r (rfl | ⟨p, hp, rfl⟩)
  · exact add_nonneg (sSup_VSet_nonneg hF) (sSup_VSet_nonneg hG)
  · exact (norm_add_le _ _).trans (add_le_add
      (le_csSup hF (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩))
      (le_csSup hG (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)))

theorem HSet_add_le {F G : Point → St} (hF : BddAbove (HSet F)) (hG : BddAbove (HSet G)) :
    sSup (HSet (F + G)) ≤ sSup (HSet F) + sSup (HSet G) := by
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro r (rfl | ⟨p, hp, p', hp', hd0, hd, rfl⟩)
  · exact add_nonneg (sSup_HSet_nonneg hF) (sSup_HSet_nonneg hG)
  · have hpos : 0 < (dist p p' / p 3) ^ (1/3 : ℝ) :=
      Real.rpow_pos_of_pos (div_pos hd0 (pos3 hp)) _
    have hn : ‖(F + G) p - (F + G) p'‖ ≤ ‖F p - F p'‖ + ‖G p - G p'‖ := by
      simp only [Pi.add_apply]
      calc ‖F p + G p - (F p' + G p')‖ = ‖(F p - F p') + (G p - G p')‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    calc ‖(F + G) p - (F + G) p'‖ / (dist p p' / p 3) ^ (1/3 : ℝ)
        ≤ (‖F p - F p'‖ + ‖G p - G p'‖) / (dist p p' / p 3) ^ (1/3 : ℝ) :=
          div_le_div_of_nonneg_right hn hpos.le
      _ = ‖F p - F p'‖ / (dist p p' / p 3) ^ (1/3 : ℝ) + ‖G p - G p'‖ / (dist p p' / p 3) ^ (1/3 : ℝ) :=
          add_div _ _ _
      _ ≤ sSup (HSet F) + sSup (HSet G) := add_le_add
          (le_csSup hF (Set.mem_insert_of_mem _ ⟨p, hp, p', hp', hd0, hd, rfl⟩))
          (le_csSup hG (Set.mem_insert_of_mem _ ⟨p, hp, p', hp', hd0, hd, rfl⟩))

/-- (R1a) Triangle inequality of the literal formula. -/
theorem Nf_add_le (q r : Fprime) : Nf (q + r) ≤ Nf q + Nf r := by
  have hq := Nf_bdd q; have hr := Nf_bdd r
  have h1 := VSet_add_le hq.1 hr.1; have h2 := HSet_add_le hq.2 hr.2
  unfold Nf NN; rw [yField_add]; linarith

theorem VSet_smul_le (c : ℝ) {F : Point → St} (hF : BddAbove (VSet F)) :
    sSup (VSet (c • F)) ≤ |c| * sSup (VSet F) := by
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro r (rfl | ⟨p, hp, rfl⟩)
  · exact mul_nonneg (abs_nonneg c) (sSup_VSet_nonneg hF)
  · rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_csSup hF (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)) (abs_nonneg c)

theorem HSet_smul_le (c : ℝ) {F : Point → St} (hF : BddAbove (HSet F)) :
    sSup (HSet (c • F)) ≤ |c| * sSup (HSet F) := by
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro r (rfl | ⟨p, hp, p', hp', hd0, hd, rfl⟩)
  · exact mul_nonneg (abs_nonneg c) (sSup_HSet_nonneg hF)
  · rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_csSup hF (Set.mem_insert_of_mem _ ⟨p, hp, p', hp', hd0, hd, rfl⟩)) (abs_nonneg c)

theorem Nf_smul_le (c : ℝ) (q : Fprime) : Nf (c • q) ≤ |c| * Nf q := by
  have hq := Nf_bdd q
  have h1 := VSet_smul_le c hq.1; have h2 := HSet_smul_le c hq.2
  unfold Nf NN; rw [yField_smul, mul_add]; linarith

/-- (R1b) Absolute homogeneity of the literal formula (`c = 0` included). -/
theorem Nf_smul (c : ℝ) (q : Fprime) : Nf (c • q) = |c| * Nf q := by
  refine le_antisymm (Nf_smul_le c q) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [abs_zero, zero_mul]; exact Nf_nonneg _
  · have h := Nf_smul_le c⁻¹ (c • q)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h
    have hc' : 0 < |c| := abs_pos.2 hc
    calc |c| * Nf q ≤ |c| * (|c|⁻¹ * Nf (c • q)) := mul_le_mul_of_nonneg_left h hc'.le
      _ = Nf (c • q) := by rw [← mul_assoc, mul_inv_cancel₀ hc'.ne', one_mul]

theorem Nf_zero : Nf (0 : Fprime) = 0 := by
  have h := Nf_smul 0 (0 : Fprime)
  rwa [zero_smul, abs_zero, zero_mul] at h

/-- The norm on `Fprime` is the literal formula `Nf`, by definition. -/
noncomputable instance instNormFprime : Norm Fprime := ⟨Nf⟩

/-- The textbook normed-space axioms for `Nf` (separation is the accepted `Nf_eq_zero`). -/
theorem Fprime_core : NormedSpace.Core ℝ Fprime where
  norm_nonneg := Nf_nonneg
  norm_smul c x := by
    show Nf (c • x) = ‖c‖ * Nf x
    rw [Real.norm_eq_abs]; exact Nf_smul c x
  norm_triangle := Nf_add_le
  norm_eq_zero_iff x := ⟨Nf_eq_zero x, fun h => h ▸ Nf_zero⟩

/-- The installed normed group: distance, uniformity and topology all induced by `Nf`. -/
noncomputable instance instNormedAddCommGroupFprime : NormedAddCommGroup Fprime :=
  NormedAddCommGroup.ofCore Fprime_core

noncomputable instance instNormedSpaceFprime : NormedSpace ℝ Fprime :=
  NormedSpace.ofCore Fprime_core

/-- Formula theorem: the installed norm is the literal `Nf`. -/
theorem norm_eq_Nf (q : Fprime) : ‖q‖ = Nf q := rfl

/-- The induced distance is `Nf` of the difference. -/
theorem dist_eq_Nf (q r : Fprime) : dist q r = Nf (q - r) := rfl

/-! ### (R2) The `w/y` class. The representative `g_w(x, y) = y⁻¹ • w` on `M`; its `FmuSub` membership
(a `C0Bound` of `rS(y)/y • w`) is carried as the explicit hypothesis `WYMem w` below. -/

/-- The `w/y` representative on `M = T³ × [0,4]` (value `0⁻¹ • w = 0` on the face `y = 0`, never read by `TV`). -/
noncomputable def gw (w : St) : MPt 0 → St := fun m => ((m.2 : ℝ))⁻¹ • w

/-- The interior `w/y` field on `Point`. -/
noncomputable def fw (w : St) : Point → St := fun p => (p 3)⁻¹ • w

/-- The one carrier fact R2 consumes: `g_w ∈ F_mu` at `(k, gamma, mu) = (0, 1/3, 0)`. -/
def WYMem (w : St) : Prop := gw w ∈ FmuSub 0 St (1/3) 0

theorem TV_gw (w : St) {p : Point} (hp : p ∈ Q0box 0) : TV 0 St (gw w) p = fw w p := by
  simp only [TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp]; rfl

theorem fw_cont (w : St) : ContinuousOn (fw w) Slab := by
  have h3 : ContinuousOn (fun p : Point => (p 3)⁻¹) Slab :=
    (continuous_apply 3).continuousOn.inv₀ (fun p hp => (ne_of_gt hp.1))
  exact h3.smul continuousOn_const

theorem fw_per (w : St) : PeriodicInterior 0 (fw w) := by
  intro p _ i
  have hne : (3 : Fin 4) ≠ Fin.castSucc i := (Fin.castSucc_lt_last i).ne'
  simp only [fw, Pi.single_eq_of_ne hne, add_zero]

/-- The quotient class of `g_w`. -/
noncomputable def clsW (w : St) (h : WYMem w) : FmuQ 0 St (1/3) 0 := mkQ' 0 St (1/3) 0 ⟨gw w, h⟩

theorem TVq_clsW (w : St) (h : WYMem w) : Set.EqOn (fw w) (TVq 0 St (1/3) 0 (clsW w h)) (Q0box 0) := by
  intro p hp; rw [clsW, TVq_mk]; exact (TV_gw w hp).symm

theorem clsW_per (w : St) (h : WYMem w) : HasPeriodicRep 0 0 (clsW w h) :=
  ⟨fw w, fw_cont w, fw_per w, TVq_clsW w h⟩

theorem yfw_eq (w : St) : Set.EqOn (fun p => p 3 • fw w p) (fun _ => w) (Q0box 0) := by
  intro p hp
  simp only [fw, smul_smul, mul_inv_cancel₀ (pos3 hp).ne', one_smul]

theorem clsW_FPred (w : St) (hw : ‖w‖ = 1) (h : WYMem w) :
    FPred (⟨clsW w h, clsW_per w h⟩ : Fper540 0 0) := by
  refine ⟨fw w, fw_cont w, fw_per w, TVq_clsW w h, 1, zero_le_one, fun p hp => ?_, fun p hp p' hp' _ => ?_⟩
  · rw [yfw_eq w hp, hw]
  · rw [yfw_eq w hp, yfw_eq w hp', sub_self, norm_zero]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg (div_nonneg dist_nonneg (pos3 hp).le) _)

/-- (R2) The `w/y` class in `Fprime`. -/
noncomputable def q1 (w : St) (hw : ‖w‖ = 1) (h : WYMem w) : Fprime :=
  ⟨⟨clsW w h, clsW_per w h⟩, clsW_FPred w hw h⟩

/-- A point of the open cell. -/
noncomputable def p0 : Point := fun i => if i = 3 then 1 else 0

theorem p0_mem : p0 ∈ Q0box 0 := by
  refine ⟨fun j => ?_, by simp [p0], by norm_num [p0]⟩
  have hne : Fin.castSucc j ≠ (3 : Fin 4) := (Fin.castSucc_lt_last j).ne
  simp only [p0, if_neg hne]
  have := a_pos 0; constructor <;> linarith

theorem NN_const (w : St) (hw : ‖w‖ = 1) : NN (fun _ => w) = 1 := by
  have hVb : BddAbove (VSet (fun _ : Point => w)) := by
    refine ⟨1, ?_⟩; rintro r (rfl | ⟨p, hp, rfl⟩)
    · exact zero_le_one
    · exact hw.le
  have hV : sSup (VSet (fun _ : Point => w)) = 1 := by
    refine le_antisymm (csSup_le (Set.insert_nonempty _ _) ?_) ?_
    · rintro r (rfl | ⟨p, hp, rfl⟩)
      · exact zero_le_one
      · exact hw.le
    · exact le_csSup hVb (Set.mem_insert_of_mem _ ⟨p0, p0_mem, hw.symm⟩)
  have hHb : BddAbove (HSet (fun _ : Point => w)) := by
    refine ⟨0, ?_⟩; rintro r (rfl | ⟨p, hp, p', hp', hd0, hd, rfl⟩)
    · exact le_rfl
    · simp
  have hH : sSup (HSet (fun _ : Point => w)) = 0 := by
    refine le_antisymm (csSup_le (Set.insert_nonempty _ _) ?_) (sSup_HSet_nonneg hHb)
    rintro r (rfl | ⟨p, hp, p', hp', hd0, hd, rfl⟩)
    · exact le_rfl
    · simp
  unfold NN; rw [hV, hH, add_zero]

/-- (R2) The `w/y` class has `Nf = 1`, hence the installed norm `‖q1‖ = 1` and `q1 ≠ 0`. -/
theorem Nf_q1 (w : St) (hw : ‖w‖ = 1) (h : WYMem w) : Nf (q1 w hw h) = 1 := by
  rw [Nf_witness_indep (q1 w hw h) (fw w) (TVq_clsW w h), NN_congr (yfw_eq w), NN_const w hw]

theorem norm_q1 (w : St) (hw : ‖w‖ = 1) (h : WYMem w) : ‖q1 w hw h‖ = 1 := Nf_q1 w hw h

theorem q1_ne_zero (w : St) (hw : ‖w‖ = 1) (h : WYMem w) : q1 w hw h ≠ 0 := by
  intro h0; have := norm_q1 w hw h; rw [h0, norm_zero] at this; exact zero_ne_one this

end KWFprime257
