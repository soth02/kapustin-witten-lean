import Wit370
import Phys321
/-! Job 370 (b) for `H_mu`: value + four scaled-derivative `C_0^(0,gamma)` functionals on the 268 recipe. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology
set_option linter.unusedSectionVars false

namespace KWFmu370
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272

abbrev St : Type := KWA1BackgroundInteraction.State

/-- The weighted field of `HmuG` (Carriers268.lean:116). -/
noncomputable def hF (k : ℕ) (mu : ℝ) (v : MState k) : Point → St := fun p => (rS (p 3)) ^ (-mu) • T268 k v p

/-- Scaled derivative along axis `i` (Carriers268.lean:118). -/
noncomputable def hD (k : ℕ) (mu : ℝ) (v : MState k) (i : Fin 4) : Point → St :=
  fun p => rS (p 3) • fderiv ℝ (hF k mu v) p (Pi.single i 1)

/-- (b) the norm functional on `H_mu`. -/
noncomputable def hmuNorm (k : ℕ) (gamma mu : ℝ) (v : MState k) : ℝ :=
  c0Norm k gamma (hF k mu v) + ∑ i : Fin 4, c0Norm k gamma (hD k mu v i)

theorem supQ_congr {E : Type*} [NormedAddCommGroup E] {k : ℕ} {F G : Point → E}
    (h : ∀ p ∈ Q0box k, F p = G p) : supQ k F = supQ k G := by
  unfold supQ; congr 1; funext p; rw [h p p.2]

theorem c0Norm_congr {E : Type*} [NormedAddCommGroup E] {k : ℕ} {gamma : ℝ} {F G : Point → E}
    (h : ∀ p ∈ Q0box k, F p = G p) : c0Norm k gamma F = c0Norm k gamma G := by
  unfold c0Norm; rw [supQ_congr h]; unfold holQ; congr 2; funext x; rw [h _ x.2.1, h _ x.2.2.1]

theorem C0Bound_congr {E : Type*} [NormedAddCommGroup E] {k : ℕ} {gamma C : ℝ} {F G : Point → E}
    (h : ∀ p ∈ Q0box k, F p = G p) (hF : C0Bound k gamma C F) : C0Bound k gamma C G :=
  ⟨fun p hp => by rw [← h p hp]; exact hF.1 p hp,
   fun p hp q hq hpq => by rw [← h p hp, ← h q hq]; exact hF.2 p hp q hq hpq⟩

theorem hF_add (k : ℕ) (mu : ℝ) (v w : MState k) : hF k mu (v + w) = hF k mu v + hF k mu w := by
  funext p; simp only [hF, map_add, Pi.add_apply, smul_add]

theorem hF_smul (k : ℕ) (mu c : ℝ) (v : MState k) : hF k mu (c • v) = c • hF k mu v := by
  funext p; simp only [hF, map_smul, Pi.smul_apply]; rw [smul_comm]

theorem hmuNorm_nonneg (k : ℕ) (gamma mu : ℝ) (v : MState k) : 0 ≤ hmuNorm k gamma mu v :=
  add_nonneg (c0Norm_nonneg _ _ _) (Finset.sum_nonneg fun i _ => c0Norm_nonneg _ _ _)

theorem hD_smul (k : ℕ) (mu c : ℝ) (v : MState k) (hv : v ∈ HmuS k mu) (i : Fin 4) :
    ∀ p ∈ Q0box k, hD k mu (c • v) i p = (c • hD k mu v i) p := by
  intro p hp
  have hd : DifferentiableAt ℝ (hF k mu v) p :=
    (hv.2.1 p hp).differentiableAt ((KWL0321.Q0box_open k).mem_nhds hp)
  have e : fderiv ℝ (c • hF k mu v) p = c • fderiv ℝ (hF k mu v) p := (hd.hasFDerivAt.const_smul c).fderiv
  simp only [hD, Pi.smul_apply, hF_smul]
  rw [e, ContinuousLinearMap.smul_apply, smul_comm]

theorem hD_add (k : ℕ) (mu : ℝ) (v w : MState k) (hv : v ∈ HmuS k mu) (hw : w ∈ HmuS k mu) (i : Fin 4) :
    ∀ p ∈ Q0box k, hD k mu (v + w) i p = (hD k mu v i + hD k mu w i) p := by
  intro p hp
  have hdv : DifferentiableAt ℝ (hF k mu v) p :=
    (hv.2.1 p hp).differentiableAt ((KWL0321.Q0box_open k).mem_nhds hp)
  have hdw : DifferentiableAt ℝ (hF k mu w) p :=
    (hw.2.1 p hp).differentiableAt ((KWL0321.Q0box_open k).mem_nhds hp)
  have e : fderiv ℝ (hF k mu v + hF k mu w) p = fderiv ℝ (hF k mu v) p + fderiv ℝ (hF k mu w) p :=
    (hdv.hasFDerivAt.add hdw.hasFDerivAt).fderiv
  simp only [hD, Pi.add_apply, hF_add]
  rw [e, ContinuousLinearMap.add_apply, smul_add]

/-- Absolute homogeneity on the carrier. -/
theorem hmuNorm_smul (k : ℕ) (mu c : ℝ) (v : MState k) (hv : v ∈ HmuS k mu) :
    hmuNorm k (1/3) mu (c • v) = |c| * hmuNorm k (1/3) mu v := by
  unfold hmuNorm
  rw [hF_smul, c0Norm_smul, mul_add, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [c0Norm_congr (hD_smul k mu c v hv i), c0Norm_smul]

theorem hmu_bounds (k : ℕ) (mu : ℝ) (v : MState k) (hv : v ∈ HmuS k mu) :
    ∃ C, 0 ≤ C ∧ C0Bound k (1/3) C (hF k mu v) ∧ ∀ i, C0Bound k (1/3) C (hD k mu v i) := by
  obtain ⟨-, -, C, hC, h0, hi⟩ := hv; exact ⟨C, hC, h0, hi⟩

/-- Triangle inequality on the carrier. -/
theorem hmuNorm_add (k : ℕ) (mu : ℝ) (v w : MState k) (hv : v ∈ HmuS k mu) (hw : w ∈ HmuS k mu) :
    hmuNorm k (1/3) mu (v + w) ≤ hmuNorm k (1/3) mu v + hmuNorm k (1/3) mu w := by
  obtain ⟨C, hC, h0, hi⟩ := hmu_bounds k mu v hv
  obtain ⟨D, hD0, g0, gi⟩ := hmu_bounds k mu w hw
  unfold hmuNorm
  have a0 := c0Norm_add hC hD0 h0 g0
  rw [← hF_add] at a0
  have ai : ∀ i ∈ (Finset.univ : Finset (Fin 4)), c0Norm k (1/3) (hD k mu (v + w) i) ≤
      c0Norm k (1/3) (hD k mu v i) + c0Norm k (1/3) (hD k mu w i) := fun i _ => by
    rw [c0Norm_congr (hD_add k mu v w hv hw i)]; exact c0Norm_add hC hD0 (hi i) (gi i)
  have := Finset.sum_le_sum ai
  rw [Finset.sum_add_distrib] at this
  linarith

/-- Definiteness, exact form, on the carrier: zero functional iff zero chart realization. -/
theorem hmuNorm_eq_zero (k : ℕ) (mu : ℝ) (v : MState k) (hv : v ∈ HmuS k mu) :
    hmuNorm k (1/3) mu v = 0 → T268 k v = 0 := by
  intro h
  obtain ⟨C, hC, h0, -⟩ := hmu_bounds k mu v hv
  have hs : 0 ≤ ∑ i : Fin 4, c0Norm k (1/3) (hD k mu v i) := Finset.sum_nonneg fun i _ => c0Norm_nonneg _ _ _
  have hz : c0Norm k (1/3) (hF k mu v) = 0 := by
    have := c0Norm_nonneg k (1/3) (hF k mu v); unfold hmuNorm at h; linarith
  have hz' := (c0Norm_eq_zero hC h0).1 hz
  funext p
  by_cases hp : p ∈ Q0box k
  · have e := hz' p hp
    have hr : 0 < rS (p 3) := rS_pos hp.2.1 hp.2.2
    simp only [hF] at e
    exact (smul_eq_zero.1 e).resolve_left (Real.rpow_pos_of_pos hr _).ne'
  · exact TV_off k v hp

/-- Converse: zero chart realization gives zero functional. -/
theorem hmuNorm_of_T_zero (k : ℕ) (mu : ℝ) (v : MState k) (h : T268 k v = 0) : hmuNorm k (1/3) mu v = 0 := by
  have h0 : hF k mu v = 0 := by funext p; simp [hF, h]
  have hd : ∀ i, hD k mu v i = 0 := fun i => by funext p; simp [hD, h0]
  unfold hmuNorm; rw [h0]; simp only [hd, c0Norm_zero, Finset.sum_const_zero, add_zero]

theorem hmuNorm_eq_zero_iff (k : ℕ) (mu : ℝ) (v : MState k) (hv : v ∈ HmuS k mu) :
    hmuNorm k (1/3) mu v = 0 ↔ T268 k v = 0 :=
  ⟨hmuNorm_eq_zero k mu v hv, hmuNorm_of_T_zero k mu v⟩

/-- C2: positive `H_mu` functional at the 272 witness. -/
theorem hmuNorm_vH_pos (k : ℕ) (mu : ℝ) : 0 < hmuNorm k (1/3) mu (vH k mu) := by
  rcases (hmuNorm_nonneg k (1/3) mu (vH k mu)).lt_or_eq with h | h
  · exact h
  · exfalso
    have hT := hmuNorm_eq_zero k mu (vH k mu) (vH_in_HmuS k mu) h.symm
    let p : Point := fun i => if i = 3 then 1 else 0
    have hp : p ∈ Q0box k := by
      refine ⟨fun j => ?_, by simp [p], by simp [p]⟩
      have : p (Fin.castSucc j) = 0 := by
        simp only [p]; rw [if_neg]; intro hj; have := congrArg Fin.val hj; simp at this; omega
      rw [this]; have := a_pos k; constructor <;> linarith
    have e := T_vH k mu hp
    rw [hT] at e
    have hb1 : b1 1 = 1 := b1.one_of_mem_closedBall (mem_closedBall_self (by norm_num [b1]))
    simp [hy, p, hb1] at e
    exact s0_ne e.symm

end KWFmu370
