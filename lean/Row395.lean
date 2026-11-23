import Incl385
import Main384
/-! Job 395: the seam row `HmuS k mu ⊆ XlamS k lam` for `lam < mu`, for a GENERAL `v`.
Clause matching (first test): the XlamS lift clause is the HmuS lift clause verbatim; the Xlam
differentiability clause follows from `T v = rS^mu • F` near each chart point (F = HmuG profile);
the weighted integral is bounded by 385's product majorant `fac`/`prod_fac_integrable` after the
pointwise density bound `dens_le_gen` (value bound C and scaled-derivative bound C from HmuG,
`|rS'| ≤ B` on `[0,4]`). The 268 carrier row `Hmu k mu ⊆ Xlam k lam` is proved first (`Hmu_sub_Xlam`),
hence 268 `HmuEmbedX` itself. Import only; no accepted module is edited. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace KWMW395
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWMW343 KWMW367 KWMW385F KWMW385

/-- The HmuG profile `F = rS^(-mu) • T v` (the `let` in `KWMW268.HmuG`). -/
def Fp (k : ℕ) (mu : ℝ) (v : MState k) : Point → St := fun p => rS (p 3) ^ (-mu) • T268 k v p

/-- The weight `p ↦ rS(p 3)^mu`. -/
def wt (mu : ℝ) : Point → ℝ := fun p => rS (p 3) ^ mu

theorem T_eq_wF {k : ℕ} {mu : ℝ} {v : MState k} {p : Point} (hp : p ∈ Q0box k) :
    T268 k v p = wt mu p • Fp k mu v p := by
  have hr := rS_pos hp.2.1 hp.2.2
  simp only [wt, Fp, smul_smul, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_smul]

theorem T_ev_wF {k : ℕ} {mu : ℝ} {v : MState k} {p : Point} (hp : p ∈ Q0box k) :
    T268 k v =ᶠ[𝓝 p] fun q => wt mu q • Fp k mu v q :=
  Filter.mem_of_superset ((KWMW268Seam.Q0box_open k).mem_nhds hp) fun _ hq => T_eq_wF hq

/-- Derivative of the weight: only the height direction. -/
def dwt (mu : ℝ) (p : Point) : Point →L[ℝ] ℝ :=
  (deriv rS (p 3) * mu * rS (p 3) ^ (mu - 1)) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3

theorem hasFDerivAt_wt (mu : ℝ) {p : Point} (h0 : 0 < p 3) (h4 : p 3 < 4) :
    HasFDerivAt (wt mu) (dwt mu p) p := by
  have h1 : HasFDerivAt (fun q : Point => q 3)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) p := hasFDerivAt_apply 3 p
  exact (hasDerivAt_prof mu h0 h4).comp_hasFDerivAt p h1

theorem hasFDerivAt_T {k : ℕ} {mu : ℝ} {v : MState k} {p : Point} (hp : p ∈ Q0box k)
    (hF : DifferentiableAt ℝ (Fp k mu v) p) :
    HasFDerivAt (T268 k v)
      (wt mu p • fderiv ℝ (Fp k mu v) p + (dwt mu p).smulRight (Fp k mu v p)) p :=
  ((hasFDerivAt_wt mu hp.2.1 hp.2.2).smul hF.hasFDerivAt).congr_of_eventuallyEq (T_ev_wF hp)

theorem single_abs_le (axis : Fin 4) : |(Pi.single axis (1:ℝ) : Fin 4 → ℝ) 3| ≤ 1 := by
  by_cases h : axis = 3
  · subst h; simp
  · rw [Pi.single_apply, if_neg (Ne.symm h)]; norm_num

/-- Pointwise scaled-derivative bound for a general HmuG profile. -/
theorem axis_le {k : ℕ} {mu B C : ℝ} {v : MState k} {p : Point} (hp : p ∈ Q0box k)
    (hB : ∀ y ∈ Icc (0:ℝ) 4, ‖deriv rS y‖ ≤ B)
    (hF : DifferentiableAt ℝ (Fp k mu v) p) (hFb : ‖Fp k mu v p‖ ≤ C)
    (hdb : ∀ i : Fin 4, ‖rS (p 3) • fderiv ℝ (Fp k mu v) p (Pi.single i 1)‖ ≤ C) (axis : Fin 4) :
    ‖rS (p 3) • fderiv ℝ (T268 k v) p (Pi.single axis 1)‖ ≤ wt mu p * (C * (1 + B * |mu|)) := by
  have hr := rS_pos hp.2.1 hp.2.2
  set r := rS (p 3) with hrdef
  set R := wt mu p with hRdef
  set d := deriv rS (p 3) with hd
  set e := (Pi.single axis (1:ℝ) : Fin 4 → ℝ) 3 with he
  have hR : 0 < R := Real.rpow_pos_of_pos hr mu
  have hrr : r * r ^ (mu - 1) = R := by
    rw [hRdef, wt, ← hrdef, Real.rpow_sub_one hr.ne']; field_simp
  have hdB : |d| ≤ B := by have := hB (p 3) ⟨hp.2.1.le, hp.2.2.le⟩; rwa [Real.norm_eq_abs] at this
  have hC : 0 ≤ C := (norm_nonneg _).trans hFb
  rw [(hasFDerivAt_T hp hF).fderiv]
  have hexp : r • (R • fderiv ℝ (Fp k mu v) p + (dwt mu p).smulRight (Fp k mu v p)) (Pi.single axis 1) =
      R • (r • fderiv ℝ (Fp k mu v) p (Pi.single axis 1)) + (d * mu * e * (r * r ^ (mu - 1))) • Fp k mu v p := by
    simp only [dwt, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, smul_add, smul_smul]
    rw [← hrdef, ← hd, ← he]
    congr 1
    · rw [mul_comm]
    · congr 1; ring
  rw [hexp, hrr]
  have h1 : ‖R • (r • fderiv ℝ (Fp k mu v) p (Pi.single axis 1))‖ ≤ R * C := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (hdb axis) hR.le
  have h2 : ‖(d * mu * e * R) • Fp k mu v p‖ ≤ R * (C * (B * |mu|)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hR]
    have he1 : |e| ≤ 1 := single_abs_le axis
    have hm : 0 ≤ |mu| := abs_nonneg mu
    have hB0 : 0 ≤ B := (abs_nonneg d).trans hdB
    calc |d| * |mu| * |e| * R * ‖Fp k mu v p‖ ≤ B * |mu| * 1 * R * C := by
          gcongr
      _ = R * (C * (B * |mu|)) := by ring
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ R * C + R * (C * (B * |mu|)) := add_le_add h1 h2
    _ = R * (C * (1 + B * |mu|)) := by ring

/-- Pointwise density bound for a general HmuG profile. -/
theorem dens_le_gen {k : ℕ} {lam mu B C : ℝ} {v : MState k} {p : Point} (hp : p ∈ Q0box k)
    (hB : ∀ y ∈ Icc (0:ℝ) 4, ‖deriv rS y‖ ≤ B)
    (hF : DifferentiableAt ℝ (Fp k mu v) p) (hFb : ‖Fp k mu v p‖ ≤ C)
    (hdb : ∀ i : Fin 4, ‖rS (p 3) • fderiv ℝ (Fp k mu v) p (Pi.single i 1)‖ ≤ C) :
    weightedDensity lam (T268 k v) p ≤
      (C ^ 2 + 4 * (C * (1 + B * |mu|)) ^ 2) * rS (p 3) ^ (2 * (mu - lam) - 1) := by
  have hr := rS_pos hp.2.1 hp.2.2
  have hR : 0 < wt mu p := Real.rpow_pos_of_pos hr mu
  have hC : 0 ≤ C := (norm_nonneg _).trans hFb
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, by norm_num⟩)
  have hK : 0 ≤ C * (1 + B * |mu|) := by positivity
  have hax : ∀ axis : Fin 4, ‖rS (p 3) • fderiv ℝ (T268 k v) p (Pi.single axis 1)‖ ^ 2 ≤
      wt mu p ^ 2 * (C * (1 + B * |mu|)) ^ 2 := fun axis => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (axis_le hp hB hF hFb hdb axis) 2
  have hsum : ∑ axis : Fin 4, ‖rS (p 3) • fderiv ℝ (T268 k v) p (Pi.single axis 1)‖ ^ 2 ≤
      4 * (wt mu p ^ 2 * (C * (1 + B * |mu|)) ^ 2) := by
    refine (Finset.sum_le_sum fun axis _ => hax axis).trans ?_
    simp
  have hval : ‖T268 k v p‖ ^ 2 ≤ wt mu p ^ 2 * C ^ 2 := by
    rw [T_eq_wF hp, norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hFb 2) (sq_nonneg _)
  have hjet : scaledJet (T268 k v) p ≤ wt mu p ^ 2 * (C ^ 2 + 4 * (C * (1 + B * |mu|)) ^ 2) := by
    unfold scaledJet; nlinarith [hsum, hval]
  have hw : 0 ≤ rS (p 3) ^ (-2 * lam - 1) := Real.rpow_nonneg hr.le _
  unfold weightedDensity
  calc rS (p 3) ^ (-2 * lam - 1) * scaledJet (T268 k v) p
      ≤ rS (p 3) ^ (-2 * lam - 1) * (wt mu p ^ 2 * (C ^ 2 + 4 * (C * (1 + B * |mu|)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hjet hw
    _ = (C ^ 2 + 4 * (C * (1 + B * |mu|)) ^ 2) * (rS (p 3) ^ (-2 * lam - 1) * wt mu p ^ 2) := by ring
    _ = (C ^ 2 + 4 * (C * (1 + B * |mu|)) ^ 2) * rS (p 3) ^ (2 * (mu - lam) - 1) := by
        rw [wt, KWMW367E.value_exp lam mu hr]

/-- The 268 carrier row: `Hmu k mu ⊆ Xlam k lam` for `lam < mu` (no `mu < 1`, no `-1 < lam`). -/
theorem Hmu_sub_Xlam (k : ℕ) {lam mu : ℝ} (h : lam < mu) : Hmu k mu ⊆ Xlam k lam := by
  intro v hv
  simp only [Hmu, HmuG, Set.mem_setOf_eq] at hv
  obtain ⟨hFd, C, _, ⟨hFb, _⟩, hdb⟩ := hv
  have hFd' : ∀ p ∈ Q0box k, DifferentiableAt ℝ (Fp k mu v) p := fun p hp =>
    hFd.differentiableAt ((KWMW268Seam.Q0box_open k).mem_nhds hp)
  refine ⟨fun p hp => ((hasFDerivAt_T hp (hFd' p hp)).differentiableAt).differentiableWithinAt, ?_⟩
  obtain ⟨B, hB⟩ := deriv_rS_bound
  have he : -1 < 2 * (mu - lam) - 1 := by linarith
  set K := C ^ 2 + 4 * (C * (1 + B * |mu|)) ^ 2 with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hG := prod_fac_integrable k K he
  have hmono : ∀ p ∈ Q0box k, ENNReal.ofReal (weightedDensity lam (T268 k v) p) ≤
      ENNReal.ofReal (∏ i, fac k K (2 * (mu - lam) - 1) i (p i)) := by
    intro p hp
    refine ENNReal.ofReal_le_ofReal ?_
    rw [prod_fac_eq _ _ hp]
    exact (dens_le_gen hp hB (hFd' p hp) (hFb p hp) (fun i => (hdb i).1 p hp)).trans
      (mul_le_mul_of_nonneg_left (rS_rpow_le _ hp.2.1 hp.2.2) hK0)
  exact ((setLIntegral_mono' (Q0box_meas k) hmono).trans (setLIntegral_le_lintegral _ _)).trans_lt
    hG.lintegral_lt_top

/-- 268 `HmuEmbedX` (Carriers268.lean:127), discharged. -/
theorem HmuEmbedX_holds (k : ℕ) (lam : ℝ) : HmuEmbedX k lam :=
  fun _ h _ => Hmu_sub_Xlam k h

/-- Card (b), the seam row: every `v ∈ HmuS k mu` lies in `XlamS k lam` for `lam < mu`. -/
theorem HmuS_sub_XlamS (k : ℕ) {lam mu : ℝ} (h : lam < mu) : HmuS k mu ⊆ XlamS k lam :=
  fun _ hv => ⟨hv.1, Hmu_sub_Xlam k h hv.2⟩

/-- Seam analogue of 268 `HmuEmbedX`, with 268's `mu < 1` binder kept verbatim. -/
def HmuEmbedXS (k : ℕ) (lam : ℝ) : Prop := ∀ mu : ℝ, lam < mu → mu < 1 → HmuS k mu ⊆ XlamS k lam

theorem HmuEmbedXS_holds (k : ℕ) (lam : ℝ) : HmuEmbedXS k lam :=
  fun _ h _ => HmuS_sub_XlamS k h

/-- Card (c): the 384 weighted field `wW k mu = r^mu * wT k` lies in `XlamS k lam` for `lam < mu`,
and its lift is tangentially non-constant. -/
theorem wW_in_XlamS (k : ℕ) {lam mu : ℝ} (h : lam < mu) : KWG2384.wW k mu ∈ XlamS k lam :=
  HmuS_sub_XlamS k h (KWG2384.wW_in_HmuS k mu)

theorem XlamS_nonconst (k : ℕ) {lam mu : ℝ} (h : lam < mu) :
    ∃ v ∈ XlamS k lam, ∃ p q : Point, lift k v p ≠ lift k v q :=
  ⟨KWG2384.wW k mu, wW_in_XlamS k h, _, _, KWG2384.wW_varies k mu⟩

end KWMW395
