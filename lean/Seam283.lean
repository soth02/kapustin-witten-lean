import Seam272
import First283
/-! Job 283: seam-crossing `H_μ` (`HmuS2`) on the periodic lift, with its C1 and C2 controls.
`FwS k mu v p = r(p₃)^(-μ) • lift k v p` is the weighted field on the whole slab (all tangential
values, seams included); `C0BoundS` is 268's `C0Bound` with `Q0box k` replaced by `Slab`, so its Hoelder
quotient compares pairs across the faces `x_i = ± a k`. `HmuGS2` keeps 272's `HmuGS` verbatim as first
clause (so `HmuGS2 ⊆ HmuGS` is definitional) and adds the slab-wide bounds for `FwS` and `r • ∂_i FwS`. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology

namespace KWHoelder283S
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272

/-- Weighted periodic lift `r^(-μ) · lift v` on `Point`. -/
noncomputable def FwS (k : ℕ) (mu : ℝ) (v : MState k) (p : Point) : KWA1BackgroundInteraction.State :=
  (rS (p 3)) ^ (-mu) • lift k v p

/-- 268's `C0Bound` with the chart cube replaced by the slab (cross-seam pairs admitted). -/
noncomputable def C0BoundS {E : Type*} [NormedAddCommGroup E] (gamma C : ℝ) (f : Point → E) : Prop :=
  (∀ p ∈ Slab, ‖f p‖ ≤ C) ∧
  (∀ p ∈ Slab, ∀ q ∈ Slab, dist p q ≤ rS (p 3) / 2 → ‖f p - f q‖ ≤ C * (dist p q / rS (p 3)) ^ gamma)

/-- `H_μ` with seam-crossing quotients (card's `HmuS2`). -/
noncomputable def HmuGS2 (k : ℕ) (gamma mu : ℝ) : Set (MState k) := {v |
  v ∈ HmuGS k gamma mu ∧ ∃ C : ℝ, 0 ≤ C ∧ C0BoundS gamma C (FwS k mu v) ∧
    ∀ i : Fin 4, C0BoundS gamma C (fun p => rS (p 3) • fderiv ℝ (FwS k mu v) p (Pi.single i 1))}

noncomputable def HmuS2 (k : ℕ) (mu : ℝ) : Set (MState k) := HmuGS2 k (1/3) mu

theorem HmuS2_sub (k : ℕ) (mu : ℝ) : HmuS2 k mu ⊆ HmuS k mu := fun _ h => h.1

/-! ## C2: the 272 witness `vH` lies in `HmuS2` (every `k`, `μ`). -/

/-- Slab version of 272's `c0_of_profile` (same proof, `Slab` for `Q0box k`). -/
theorem c0_of_profile_slab (phi : ℝ → KWA1BackgroundInteraction.State) (hc : HasCompactSupport phi)
    (hd : ContDiff ℝ 1 phi) : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ C : ℝ, C0 ≤ C → ∀ F : Point → KWA1BackgroundInteraction.State,
      (∀ p ∈ Slab, F p = phi (p 3)) → C0BoundS (1/3) C F := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hd.continuous
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd le_rfl
  refine ⟨|B| + 4 * L, by positivity, fun C hC F hF => ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩⟩
  · rw [hF p hp]; have := hB (p 3); have := le_abs_self B; have : (0:ℝ) ≤ L := L.2; linarith
  · rw [hF p hp, hF q hq, ← dist_eq_norm]
    have hr : 0 < rS (p 3) := rS_pos hp.1 hp.2
    have hr4 : rS (p 3) ≤ 4 := rS_le4 hp.1.le hp.2.le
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

theorem FwS_vH (k : ℕ) (mu : ℝ) {p : Point} (hp : p ∈ Slab) : FwS k mu (vH k mu) p = hy (p 3) := by
  simp only [FwS, lift, dif_pos (show p 3 ∈ Icc (0:ℝ) 4 from ⟨hp.1.le, hp.2.le⟩)]
  show rS (p 3) ^ (-mu) • (rS (p 3) ^ mu • hy (p 3)) = hy (p 3)
  have hr : 0 < rS (p 3) := rS_pos hp.1 hp.2
  rw [smul_smul, Real.rpow_neg hr.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr mu).ne', one_smul]

/-- C2 (compiled): `vH k μ ∈ HmuS2 k μ` — the seam-crossing quotients hold for the 272 witness. -/
theorem vH_in_HmuS2 (k : ℕ) (mu : ℝ) : vH k mu ∈ HmuS2 k mu := by
  have hF : ∀ p ∈ Slab, FwS k mu (vH k mu) p = hy (p 3) := fun p hp => FwS_vH k mu hp
  have hev : ∀ p ∈ Slab, FwS k mu (vH k mu) =ᶠ[𝓝 p] (fun q : Point => hy (q 3)) :=
    fun p hp => Filter.eventually_of_mem (Slab_open.mem_nhds hp) fun q hq => hF q hq
  refine ⟨vH_in_HmuS k mu, ?_⟩
  obtain ⟨C0, hC0, hC0b⟩ := c0_of_profile_slab hy hy_cs (hy_cd.of_le (by norm_num))
  choose Ci hCi0 hCib using fun i : Fin 4 => c0_of_profile_slab (kprof i) (kprof_cs i) (kprof_cd i)
  have hsum : ∀ i, Ci i ≤ ∑ j, Ci j := fun i =>
    Finset.single_le_sum (fun j _ => hCi0 j) (Finset.mem_univ i)
  have hS : 0 ≤ ∑ j, Ci j := Finset.sum_nonneg fun j _ => hCi0 j
  refine ⟨C0 + ∑ j, Ci j, by linarith, hC0b _ (by linarith) _ hF, fun i => hCib i _ (by linarith [hsum i]) _ ?_⟩
  intro p hp
  rw [(hev p hp).fderiv_eq, (hy_hasFDeriv p).fderiv]
  rfl

theorem HmuS2_nonzero (k : ℕ) (mu : ℝ) : ∃ v ∈ HmuS2 k mu, v ≠ 0 :=
  ⟨vH k mu, vH_in_HmuS2 k mu, vH_ne_zero k mu⟩

/-! ## C1: the 268 seam-jump field `u` violates the cross-seam value quotient for every `C`. -/

theorem rS_c : rS (11/30) = 11/30 := rS_lo (by norm_num)

theorem dist_pP_pM {ε : ℝ} (h0 : 0 < ε) : dist (pP ε) (pM ε) ≤ 2 * ε := by
  rw [dist_pi_le_iff (by linarith)]
  intro i; rw [Real.dist_eq]
  fin_cases i <;> simp [pP, pM] <;> first | linarith | (rw [abs_le]; constructor <;> linarith)

theorem pP_slab (ε : ℝ) : pP ε ∈ Slab := ⟨by simp [pP], by simp [pP]; norm_num⟩
theorem pM_slab (ε : ℝ) : pM ε ∈ Slab := ⟨by simp [pM], by simp [pM]; norm_num⟩

theorem FwS_u_pP {mu ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1/80) :
    FwS 0 mu KWMW268Seam.u (pP ε) = (11/30 : ℝ) ^ (-mu) • KWMW268Seam.G KWMW268Seam.c1 := by
  simp only [FwS]
  rw [lift_pP, u_plus_val h0 h1, show pP ε 3 = 11/30 by simp [pP], rS_c]

theorem FwS_u_pM {mu ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1/80) : FwS 0 mu KWMW268Seam.u (pM ε) = 0 := by
  simp only [FwS]
  rw [lift_pM, (KWMW268Seam.u_jumps h0 h1).2, smul_zero]

/-- C1 (compiled): no constant `C` gives the cross-seam value quotient for the seam-jump field. -/
theorem u_violates_seam (mu C : ℝ) :
    ¬ (∀ p ∈ Slab, ∀ q ∈ Slab, dist p q ≤ rS (p 3) / 2 →
      ‖FwS 0 mu KWMW268Seam.u p - FwS 0 mu KWMW268Seam.u q‖ ≤ C * (dist p q / rS (p 3)) ^ (1/3 : ℝ)) := by
  intro h
  set K : ℝ := ‖(11/30 : ℝ) ^ (-mu) • KWMW268Seam.G KWMW268Seam.c1‖ with hK
  have hKpos : 0 < K := by
    rw [hK, norm_smul]
    exact mul_pos (norm_pos_iff.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne') (norm_pos_iff.mpr Gc1_ne)
  set s : ℝ := min (K / (2 * (|C| + 1))) (1/4) with hs
  have s0 : 0 < s := lt_min (div_pos hKpos (by positivity)) (by norm_num)
  have s1 : s ≤ 1/4 := min_le_right _ _
  have s2 : s ≤ K / (2 * (|C| + 1)) := min_le_left _ _
  set ε : ℝ := (11/30) * s ^ 3 / 2 with hε
  have e0 : 0 < ε := by positivity
  have s3 : s ^ 3 ≤ (1/4) ^ 3 := pow_le_pow_left₀ s0.le s1 3
  have e1 : ε < 1/80 := by rw [hε]; nlinarith
  have hd := dist_pP_pM e0
  have hy3 : pP ε 3 = 11/30 := by simp [pP]
  have hle : dist (pP ε) (pM ε) ≤ rS (pP ε 3) / 2 := by
    rw [hy3, rS_c]; have : s ^ 3 ≤ 1 := by nlinarith
    nlinarith
  have hb := h _ (pP_slab ε) _ (pM_slab ε) hle
  rw [FwS_u_pP e0 e1, FwS_u_pM e0 e1, sub_zero, hy3, rS_c] at hb
  have hq : dist (pP ε) (pM ε) / (11/30) ≤ s ^ 3 := by
    rw [div_le_iff₀ (by norm_num)]; rw [hε] at hd; linarith
  have hroot : (s ^ 3) ^ (1/3 : ℝ) = s := by
    rw [show (1/3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast s0.le (by norm_num)
  have hmono : (dist (pP ε) (pM ε) / (11/30)) ^ (1/3 : ℝ) ≤ s := by
    rw [← hroot]; exact Real.rpow_le_rpow (div_nonneg dist_nonneg (by norm_num)) hq (by norm_num)
  have hx0 : 0 ≤ (dist (pP ε) (pM ε) / (11/30)) ^ (1/3 : ℝ) := Real.rpow_nonneg (div_nonneg dist_nonneg (by norm_num)) _
  have hC : C * (dist (pP ε) (pM ε) / (11/30)) ^ (1/3 : ℝ) ≤ (|C| + 1) * s := by
    have := le_abs_self C
    nlinarith [mul_le_mul_of_nonneg_left hmono (by positivity : (0:ℝ) ≤ |C| + 1)]
  have hs' : (|C| + 1) * s ≤ K / 2 := by
    have hpos : (0:ℝ) < 2 * (|C| + 1) := by positivity
    rw [le_div_iff₀ hpos] at s2
    nlinarith
  rw [← hK] at hb
  linarith

theorem u_not_HmuS2_value (mu : ℝ) : KWMW268Seam.u ∉ HmuS2 0 mu := by
  rintro ⟨-, C, -, hb, -⟩
  exact u_violates_seam mu C hb.2

end KWHoelder283S
