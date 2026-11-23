import Controls350
import Bind321
/-! Review-owned controls for job 350 (reviewer; not producer evidence).
* R1 non-vacuity of the [H-L0] row hypotheses: for every k, lam there is u ∈ XlamS k lam and m with chart k m ∈ Q0box k.
* R2 the producer's diagnosis is load-bearing: above height 2 (at 7/2) the 149 background differs from the
  standard reference background that 306/321 `PhysLm0` transports.
* R3 the row, specialised at the nonvacuity point, is usable (instantiation by application).
* R4-R6 correction to RESULT residual 2: `Below2` follows from 233 `P1` (HeightPatch: 0 < y <= 1), and
  SeamProp268 at `L0 k` holds from the box clause + P1 (no closedness, no `Below2`), so 321's
  `box_seam_L0` rebinds to `L0`. -/
noncomputable section
open Set Filter
open scoped Classical Topology

namespace KWL0350Rev
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0321 KWL0350

open KWL0284 in
theorem R1_row_nonvacuous (k : ℕ) (lam : ℝ) :
    ∃ u : MState k, u ∈ XlamS k lam ∧ ∃ m : MPt k, chart k m ∈ Q0box k :=
  ⟨KWMW272X.wX k, KWMW272X.wX_in_XlamS k lam, proj k _ (Q0box_y (KWL0321C.ip_mem k)), by
    rw [KWMW268N.chart_proj k (KWL0321C.ip_mem k)]; exact KWL0321C.ip_mem k⟩

theorem deriv_rS_hi {y : ℝ} (hy : 3 < y) : deriv rS y = -1 := by
  have hev : rS =ᶠ[𝓝 y] (fun x => 4 - x) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hy) fun x hx => rS_hi (le_of_lt hx)
  rw [hev.deriv_eq]
  exact ((hasDerivAt_id' y).const_sub 4).deriv

theorem R2_bg_ne_std_hi (p : Point) (hp : p 3 = 7/2) :
    bg149.2 p ≠ KWA4NahmPhysicalConnection.standardReference.2 p := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp only [bg149, f149, hp, deriv_rS_hi (by norm_num : (3 : ℝ) < 7/2),
    rS_hi (by norm_num : (3 : ℝ) ≤ 7/2), KWA4NahmPhysicalConnection.standardReference] at h0
  norm_num [KWA4NahmTau.standardTriad] at h0

theorem R3_row_at_witness (k : ℕ) (lam : ℝ) (m : MPt k) (hq : chart k m ∈ Q0box k) :
    L0 k (KWMW272X.wX k) m =
      KWA1Operator.physicalLinear bg149 (corrOf (T268 k (KWMW272X.wX k))) (chart k m) :=
  hL0_row k lam (KWMW272X.wX_in_XlamS k lam) m hq

theorem R4_below2_of_P1 (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point) (N : ℕ)
    (hP1 : KWFinal233.P1 Qstar Ω) : Below2 Ω N := fun n _ p hp => by
  have := ((hP1 n).1 p hp).2
  linarith

theorem R5_seam_L0_P1 (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point) (N k : ℕ)
    (hP1 : KWFinal233.P1 Qstar Ω) (hbox : ∀ n < N, Ω n ⊆ Q0box k)
    (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ) : SeamProp268 k (L0 k) Gm lam Ω N := by
  intro n hn w hw
  have hO : IsOpen (halfSpace \ Ω n) := (hP1 n).2.1
  have hB := R4_below2_of_P1 Qstar Ω N hP1
  have hmem := ext_mem_DomT k hw.1
  funext m
  show extS268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (Pstd w)) m =
    L0 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w))) m
  rw [L0_eq k hmem]
  have hE : ∀ q ∈ Q0box k, T268 k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w))) =ᶠ[𝓝 q]
      correctionValue w := fun q hq => T_ext_ev k w hq
  simp only [KWReal196.cutR, LinearMap.coe_mk, AddHom.coe_mk, one_smul] at hE
  simp only [extS268, extV, LinearMap.comp_apply, LinearMap.funLeft_apply, KWReal196.cutR, LinearMap.coe_mk,
    AddHom.coe_mk, one_smul, phys149]
  by_cases hq : chart k m ∈ Q0box k
  · have hh : chart k m ∈ halfSpace := hq.2.1
    simp only [if_pos hh, if_pos hq]
    rw [P149_local _ _ _ (hE _ hq) (cv_diff hw.1 hh)]
    by_cases hΩ : chart k m ∈ Ω n
    · exact (P149_eq_Pstd w _ (hB n hn _ hΩ)).symm
    · have hev : correctionValue w =ᶠ[𝓝 (chart k m)] correctionValue (0 : Correction) := by
        filter_upwards [hO.mem_nhds ⟨hh, hΩ⟩] with q hq'
        rw [hw.2.1 q hq'.1 hq'.2]; rfl
      have hz0 : DifferentiableAt ℝ (correctionValue (0 : Correction)) (chart k m) := by
        show DifferentiableAt ℝ (fun _ => (0 : KWA1BackgroundInteraction.State)) _
        exact differentiableAt_const _
      rw [Pstd_local w 0 _ hev hz0, P149_local w 0 _ hev hz0, Pstd_zero pstdLin, P149_zero]
  · simp only [if_neg hq]
    by_cases hh : chart k m ∈ halfSpace
    · simp only [if_pos hh]
      have hnot : chart k m ∉ Ω n := fun h => hq (hbox n hn h)
      have hev : correctionValue w =ᶠ[𝓝 (chart k m)] correctionValue (0 : Correction) := by
        filter_upwards [hO.mem_nhds ⟨hh, hnot⟩] with q hq'
        rw [hw.2.1 q hq'.1 hq'.2]; rfl
      have hz0 : DifferentiableAt ℝ (correctionValue (0 : Correction)) (chart k m) := by
        show DifferentiableAt ℝ (fun _ => (0 : KWA1BackgroundInteraction.State)) _
        exact differentiableAt_const _
      rw [Pstd_local w 0 _ hev hz0]
      exact Pstd_zero pstdLin _
    · simp [hh]

theorem R6_box_seam_L0 (Qstar : Set KWTargetApproximation.BoundaryPoint) (hQ : IsCompact Qstar)
    (Ω : ℕ → Set Point) (N : ℕ) (hP1 : KWFinal233.P1 Qstar Ω) :
    ∃ k : ℕ, (∀ n < N, Ω n ⊆ Q0box k) ∧
      ∀ (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ), SeamProp268 k (L0 k) Gm lam Ω N := by
  obtain ⟨k, hk⟩ := KWL0321Bind.box_of_P1 Qstar hQ Ω hP1
  exact ⟨k, fun n _ => hk n, R5_seam_L0_P1 Qstar Ω N k hP1 (fun n _ => hk n)⟩

end KWL0350Rev
