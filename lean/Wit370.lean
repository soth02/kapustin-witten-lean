import Norm370
/-! Job 370 (C2) witnesses and (c) the F1 seam-crossing quotient as a named Prop. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology
set_option linter.unusedSectionVars false

namespace KWFmu370
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scaled Hoelder bound on an arbitrary point set `S` (the 268 recipe with `Q0box` replaced by `S`). -/
def C0On (S : Set Point) (gamma C : ℝ) (F : Point → E) : Prop :=
  (∀ p ∈ S, ‖F p‖ ≤ C) ∧
  (∀ p ∈ S, ∀ q ∈ S, dist p q ≤ rS (p 3) / 2 → ‖F p - F q‖ ≤ C * (dist p q / rS (p 3)) ^ gamma)

theorem C0On_Q0box (k : ℕ) (gamma C : ℝ) (F : Point → E) : C0On (Q0box k) gamma C F ↔ C0Bound k gamma C F :=
  Iff.rfl

/-- Generic copy of 272's `c0_of_profile` (Seam272.lean:161), any value space, any set of interior heights. -/
theorem c0_profile (S : Set Point) (hS : ∀ p ∈ S, 0 < p 3 ∧ p 3 < 4) (phi : ℝ → E)
    (hc : HasCompactSupport phi) (hd : ContDiff ℝ 1 phi) : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ C : ℝ, C0 ≤ C →
      ∀ F : Point → E, (∀ p ∈ S, F p = phi (p 3)) → C0On S (1/3) C F := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hd.continuous
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd le_rfl
  refine ⟨|B| + 4 * L, by positivity, fun C hC F hF => ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩⟩
  · rw [hF p hp]; have := hB (p 3); have := le_abs_self B; have : (0:ℝ) ≤ L := L.2; linarith
  · rw [hF p hp, hF q hq, ← dist_eq_norm]
    have hr : 0 < rS (p 3) := rS_pos (hS p hp).1 (hS p hp).2
    have hr4 : rS (p 3) ≤ 4 := rS_le4 (hS p hp).1.le (hS p hp).2.le
    set x := dist p q / rS (p 3) with hx
    have x0 : 0 ≤ x := div_nonneg dist_nonneg hr.le
    have x1 : x ≤ 1 := by rw [hx, div_le_one hr]; linarith
    have hxr : x ≤ x ^ (1/3 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge' x0 x1 (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (1/3:ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have hdist : dist p q = rS (p 3) * x := by rw [hx]; field_simp
    have h1 : dist (phi (p 3)) (phi (q 3)) ≤ L * dist p q :=
      (hL.dist_le_mul (p 3) (q 3)).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist p q 3) L.2)
    have hL0 : (0:ℝ) ≤ L := L.2
    have hxp : 0 ≤ x ^ (1/3 : ℝ) := Real.rpow_nonneg x0 _
    have h2 : (L : ℝ) * dist p q ≤ 4 * L * x ^ (1/3 : ℝ) := by
      rw [hdist]; nlinarith [mul_le_mul_of_nonneg_left hr4 (mul_nonneg hL0 x0)]
    have h3 : 4 * (L : ℝ) * x ^ (1/3 : ℝ) ≤ C * x ^ (1/3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by have := abs_nonneg B; linarith) hxp
    linarith

/-! ### Source-valued witness in `FmuS k mu` (C2). -/

abbrev Val : Type := KWAlignedAugmentedSource.Value

noncomputable def t0 : Val := Classical.choose (exists_ne (0 : Val))
theorem t0_ne : t0 ≠ 0 := Classical.choose_spec (exists_ne (0 : Val))

noncomputable def gy (y : ℝ) : Val := b1 y • t0
theorem gy_cd : ContDiff ℝ 2 gy := b1.contDiff.smul contDiff_const
theorem gy_cs : HasCompactSupport gy := b1.hasCompactSupport.smul_right

/-- `f(x, y) = r(y)^(mu-1) b1(y) t0` on `M` (tangentially constant). -/
noncomputable def vF (k : ℕ) (mu : ℝ) : MSource k := fun m => rS (m.2 : ℝ) ^ (mu - 1) • gy (m.2 : ℝ)

theorem wt_vF (k : ℕ) (mu : ℝ) {p : Point} (hp : p ∈ Q0box k) : wt k mu (vF k mu) p = gy (p 3) := by
  simp only [wt, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp]
  show rS (p 3) ^ (-(mu - 1)) • (rS (p 3) ^ (mu - 1) • gy (p 3)) = gy (p 3)
  have hr : 0 < rS (p 3) := rS_pos hp.2.1 hp.2.2
  rw [smul_smul, Real.rpow_neg hr.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr _).ne', one_smul]

theorem vF_in_FmuS (k : ℕ) (mu : ℝ) : vF k mu ∈ FmuS k mu := by
  obtain ⟨C0, hC0, h⟩ := c0_profile (Q0box k) (fun p hp => ⟨hp.2.1, hp.2.2⟩) gy gy_cs (gy_cd.of_le (by norm_num))
  exact ⟨C0, hC0, h C0 le_rfl _ fun p hp => wt_vF k mu hp⟩

theorem vF_ne_zero (k : ℕ) (mu : ℝ) : vF k mu ≠ 0 := by
  intro h
  have e := congrFun h ((fun _ => 0), ⟨1, by norm_num, by norm_num⟩)
  have hb : b1 1 = 1 := b1.one_of_mem_closedBall (mem_closedBall_self (by norm_num [b1]))
  simp only [vF, gy, hb, one_smul, rS_lo (by norm_num : (1:ℝ) ≤ 2), Real.one_rpow, Pi.zero_apply] at e
  exact t0_ne e

theorem FmuS_nonzero (k : ℕ) (mu : ℝ) : ∃ f ∈ FmuS k mu, f ≠ 0 := ⟨vF k mu, vF_in_FmuS k mu, vF_ne_zero k mu⟩

/-- Positive norm at the witness (the functional is not identically zero on the carrier). -/
theorem fmuNorm_vF_pos (k : ℕ) (mu : ℝ) : 0 < fmuNorm k (1/3) mu (vF k mu) := by
  obtain ⟨C, hC, hb⟩ := vF_in_FmuS k mu
  rcases (fmuNorm_nonneg k (1/3) mu (vF k mu)).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz := (c0Norm_eq_zero hC hb).1 h.symm
    let p : Point := fun i => if i = 3 then 1 else 0
    have hp : p ∈ Q0box k := by
      refine ⟨fun j => ?_, by simp [p], by simp [p]⟩
      have : p (Fin.castSucc j) = 0 := by
        simp only [p]; rw [if_neg]; intro hj; have := congrArg Fin.val hj; simp at this; omega
      rw [this]; have := a_pos k; constructor <;> linarith
    have e := hz p hp
    rw [wt_vF k mu hp] at e
    have hb1 : b1 1 = 1 := b1.one_of_mem_closedBall (mem_closedBall_self (by norm_num [b1]))
    simp [gy, p, hb1] at e
    exact t0_ne e

/-! ### Refuting elements (C2). -/

/-- Carrier refuter: a field supported on the boundary height `y = 0` has zero realization, so it lies
in `FmuS` with zero functional although it is nonzero: definiteness holds only modulo `ker T`. -/
noncomputable def zB (k : ℕ) : MSource k := fun m => if (m.2 : ℝ) = 0 then t0 else 0

theorem TV_zB (k : ℕ) : TV k Val (zB k) = 0 := by
  funext p
  by_cases hp : p ∈ Q0box k
  · simp only [TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp, Pi.zero_apply, zB]
    rw [if_neg]; show p 3 ≠ 0; exact hp.2.1.ne'
  · exact TV_off k _ hp

theorem zB_in_FmuS (k : ℕ) (mu : ℝ) : zB k ∈ FmuS k mu :=
  ⟨0, le_rfl, by
    have : wt k mu (zB k) = 0 := by funext p; simp [wt, TV_zB]
    rw [this]; exact C0Bound_zero k (1/3)⟩

theorem zB_ne_zero (k : ℕ) : zB k ≠ 0 := by
  intro h
  have e := congrFun h ((fun _ => 0), ⟨0, le_rfl, by norm_num⟩)
  simp only [zB, Pi.zero_apply, if_pos rfl] at e
  exact t0_ne e

theorem fmuNorm_zB (k : ℕ) (mu : ℝ) : fmuNorm k (1/3) mu (zB k) = 0 :=
  (fmuNorm_eq_zero (zB_in_FmuS k mu)).2 (TV_zB k)

/-- Full definiteness on `MPt k → Val` is refuted (faithfulness item, not a missing object). -/
theorem not_definite (k : ℕ) (mu : ℝ) :
    ¬ ∀ f ∈ FmuS k mu, fmuNorm k (1/3) mu f = 0 → f = 0 :=
  fun h => zB_ne_zero k (h _ (zB_in_FmuS k mu) (fmuNorm_zB k mu))

/-! ### (c) F1: seam-crossing quotient, stated on the slab through the periodic lift. -/

/-- Order-0 weighted periodic lift. -/
noncomputable def wtS (k : ℕ) (mu : ℝ) (f : MPt k → E) : Point → E :=
  fun p => rS (p 3) ^ (-(mu - 1)) • lift k f p

/-- F1 (named Prop): the 268 recipe on the whole slab, i.e. Hoelder quotients across the torus seam. -/
def F1Seam (k : ℕ) (gamma mu : ℝ) (f : MPt k → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ C0On Slab gamma C (wtS k mu f)

theorem Q0box_sub_Slab (k : ℕ) : Q0box k ⊆ Slab := fun _ hp => ⟨hp.2.1, hp.2.2⟩

theorem wtS_eq_wt (k : ℕ) (mu : ℝ) (f : MPt k → E) {p : Point} (hp : p ∈ Q0box k) :
    wtS k mu f p = wt k mu f p := by
  simp only [wtS, wt, lift, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp, dif_pos (Q0box_y hp)]

/-- F1 implies the cube-local carrier (F1 is the stronger, seam-crossing clause). -/
theorem F1Seam_sub (k : ℕ) (gamma mu : ℝ) (f : MPt k → E) (h : F1Seam k gamma mu f) : f ∈ FmuG k E gamma mu := by
  obtain ⟨C, hC, hs, hh⟩ := h
  refine ⟨C, hC, fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · rw [← wtS_eq_wt k mu f hp]; exact hs p (Q0box_sub_Slab k hp)
  · rw [← wtS_eq_wt k mu f hp, ← wtS_eq_wt k mu f hq]
    exact hh p (Q0box_sub_Slab k hp) q (Q0box_sub_Slab k hq) hpq

/-- F1 satisfier: the source witness `vF` (tangentially constant). -/
theorem vF_F1 (k : ℕ) (mu : ℝ) : F1Seam k (1/3) mu (vF k mu) := by
  obtain ⟨C0, hC0, h⟩ := c0_profile Slab (fun p hp => hp) gy gy_cs (gy_cd.of_le (by norm_num))
  refine ⟨C0, hC0, h C0 le_rfl _ fun p hp => ?_⟩
  have hy : p 3 ∈ Icc (0:ℝ) 4 := ⟨hp.1.le, hp.2.le⟩
  simp only [wtS, lift, dif_pos hy]
  show rS (p 3) ^ (-(mu - 1)) • (rS (p 3) ^ (mu - 1) • gy (p 3)) = gy (p 3)
  have hr : 0 < rS (p 3) := rS_pos hp.1 hp.2
  rw [smul_smul, Real.rpow_neg hr.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr _).ne', one_smul]

end KWFmu370
