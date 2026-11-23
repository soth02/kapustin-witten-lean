import CRadialIdentity
import CRadialHardy
import CRadialQuadratic

/-! # Gate C — the conditional radial energy estimate

Assembles Gate A (the radial identity) and Gate B (Hilbert-valued Hardy).  Neither
is re-imported as an analytic assumption: both are theorems proved in this batch.

The genuinely remaining hypotheses are **explicit arguments**:
* `AngularFormNonneg J B` — nonnegativity of the angular quadratic form.  It does
  **not** follow from `SymmetricPair` or from a large operator norm.  Supplying it
  for the actual angular operator is a spectral obligation discharged elsewhere.
* `AngularGraphBound A J B C_Z` — the angular graph bound.

This is an **engine** for the written model estimate, not charge-one coercivity.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace KWCRadialEstimate

open MeasureTheory Set intervalIntegral
open KWCRadialInterface KWCRadialIdentity KWCRadialHardy KWCRadialQuadratic
open scoped ContDiff Topology InnerProductSpace RealInnerProductSpace

variable {E G F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## The five radial quantities -/

/-- `P = ∫ ‖V′‖²`, the radial-derivative energy. -/
def Prad (J : G →L[ℝ] E) (U : ℝ → G) (c d : ℝ) : ℝ :=
  ∫ r in c..d, ‖J (deriv U r)‖ ^ 2
/-- `Q = ∫ (‖W‖² + ⟪V, W⟫)/r²`, the angular-form energy. -/
def Qrad (J B : G →L[ℝ] E) (U : ℝ → G) (c d : ℝ) : ℝ :=
  ∫ r in c..d, (‖B (U r)‖ ^ 2 + ⟪J (U r), B (U r)⟫_ℝ) / r ^ 2
/-- `R = ∫ ‖V/r‖²`, the Hardy term in the `J` channel. -/
def Rrad (J : G →L[ℝ] E) (U : ℝ → G) (c d : ℝ) : ℝ :=
  ∫ r in c..d, ‖r⁻¹ • J (U r)‖ ^ 2
/-- `S = ∫ ‖W/r‖²`, the Hardy term in the `B` channel. -/
def Srad (B : G →L[ℝ] E) (U : ℝ → G) (c d : ℝ) : ℝ :=
  ∫ r in c..d, ‖r⁻¹ • B (U r)‖ ^ 2
/-- `E_rad = ∫ ‖V′ + W/r‖²`, the total radial energy. -/
def Erad (J B : G →L[ℝ] E) (U : ℝ → G) (c d : ℝ) : ℝ :=
  ∫ r in c..d, ‖J (deriv U r) + r⁻¹ • B (U r)‖ ^ 2
/-- `∫ ‖A(U)/r‖²`, the quantity the graph bound controls. -/
def Arad (A : G →L[ℝ] F) (U : ℝ → G) (c d : ℝ) : ℝ :=
  ∫ r in c..d, ‖r⁻¹ • A (U r)‖ ^ 2

/-- The angular graph bound: `‖A u‖² ≤ C_Z (‖B u‖² + ‖J u‖²)` for every `u`. -/
def AngularGraphBound (A : G →L[ℝ] F) (J B : G →L[ℝ] E) (CZ : ℝ) : Prop :=
  ∀ u : G, ‖A u‖ ^ 2 ≤ CZ * (‖B u‖ ^ 2 + ‖J u‖ ^ 2)

variable {J B : G →L[ℝ] E} {A : G →L[ℝ] F} {U : ℝ → G} {c d CZ : ℝ}

/-! ## Smoothness and continuity plumbing -/

omit [CompleteSpace E] in
theorem contDiff_comp_clm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : G →L[ℝ] H) (hU : ContDiff ℝ (∞ : WithTop ℕ∞) U) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun r => T (U r)) := T.contDiff.comp hU

theorem deriv_comp_clm (T : G →L[ℝ] E) (hU : ContDiff ℝ (∞ : WithTop ℕ∞) U) (r : ℝ) :
    deriv (fun s => T (U s)) r = T (deriv U r) :=
  (hasDerivAt_comp_clm T (fun s => hasDerivAt_of_contDiff hU s) r).deriv

omit [CompleteSpace E] in
/-- `r ↦ ‖r⁻¹ • T (U r)‖²` is continuous away from `r = 0`. -/
theorem continuousOn_invSmul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : G →L[ℝ] H) (hU : ContDiff ℝ (∞ : WithTop ℕ∞) U) (hne : ∀ r ∈ uIcc c d, r ≠ 0) :
    ContinuousOn (fun r : ℝ => ‖r⁻¹ • T (U r)‖ ^ 2) (uIcc c d) := by
  refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
  exact (continuousOn_id.inv₀ hne).smul (contDiff_comp_clm T hU).continuous.continuousOn

omit [CompleteSpace E] in
/-- The `Q`-integrand is continuous away from `r = 0`. -/
theorem continuousOn_qint (J B : G →L[ℝ] E) (hU : ContDiff ℝ (∞ : WithTop ℕ∞) U)
    (hne : ∀ r ∈ uIcc c d, r ≠ 0) :
    ContinuousOn (fun r : ℝ => (‖B (U r)‖ ^ 2 + ⟪J (U r), B (U r)⟫_ℝ) / r ^ 2) (uIcc c d) := by
  have hVc : Continuous fun r => J (U r) := (contDiff_comp_clm J hU).continuous
  have hWc : Continuous fun r => B (U r) := (contDiff_comp_clm B hU).continuous
  refine ContinuousOn.div ?_ (continuousOn_id.pow 2) (fun r hr => pow_ne_zero 2 (hne r hr))
  exact (hWc.norm.pow 2).continuousOn.add (hVc.inner hWc).continuousOn

/-! ## The chain -/

/-- **C1. `E_rad = P + Q`** — Gate A specialised to vanishing endpoints. -/
theorem erad_eq (hsym : SymmetricPair J B) (hU : ContDiff ℝ (∞ : WithTop ℕ∞) U)
    (hc : 0 < c) (hcd : c ≤ d) (hUc : U c = 0) (hUd : U d = 0) :
    Erad J B U c d = Prad J U c d + Qrad J B U c d :=
  radial_ibp_zero_ends J B hsym hU hc hcd hUc hUd

omit [CompleteSpace E] in
/-- **C2. `Q ≥ 0`** — from the explicit angular-form hypothesis, nothing else. -/
theorem qrad_nonneg (hform : AngularFormNonneg J B) (hc : 0 < c) (hcd : c ≤ d) :
    0 ≤ Qrad J B U c d := by
  refine intervalIntegral.integral_nonneg hcd (fun r hr => ?_)
  have hr0 : 0 < r := lt_of_lt_of_le hc hr.1
  exact div_nonneg (hform (U r)) (by positivity)

/-- **C3. `P ≤ E_rad`.** -/
theorem prad_le_erad (hsym : SymmetricPair J B) (hform : AngularFormNonneg J B)
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) U) (hc : 0 < c) (hcd : c ≤ d)
    (hUc : U c = 0) (hUd : U d = 0) :
    Prad J U c d ≤ Erad J B U c d := by
  rw [erad_eq hsym hU hc hcd hUc hUd]
  linarith [qrad_nonneg (J := J) (B := B) (U := U) hform hc hcd]

/-- **C4. `R ≤ 4 P`** — Gate B applied to the radial field `J ∘ U`.
The constant `4` is Gate B's; it is proved there not to be optimal. -/
theorem rrad_le_prad (hU : ContDiff ℝ (∞ : WithTop ℕ∞) U) (hc : 0 < c) (hcd : c ≤ d)
    (hUc : U c = 0) (hUd : U d = 0) :
    Rrad J U c d ≤ 4 * Prad J U c d := by
  have hV : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r => J (U r)) := contDiff_comp_clm J hU
  have h := hardy_smul hV hc hcd (by simp [hUc]) (by simp [hUd])
  unfold Rrad Prad
  refine h.trans_eq ?_
  congr 1
  exact intervalIntegral.integral_congr (fun r _ => by rw [deriv_comp_clm J hU r])

omit [CompleteSpace E] in
/-- **C5. `S ≤ 2 Q + R`** — the vector quadratic inequality, divided by `r²`. -/
theorem srad_le (hU : ContDiff ℝ (∞ : WithTop ℕ∞) U) (hc : 0 < c) (hcd : c ≤ d) :
    Srad B U c d ≤ 2 * Qrad J B U c d + Rrad J U c d := by
  have hne : ∀ r ∈ uIcc c d, r ≠ 0 := KWCHalfLineHardy.ne_zero_of_mem hc hcd
  have hS := continuousOn_invSmul (c := c) (d := d) B hU hne
  have hQ := continuousOn_qint (c := c) (d := d) J B hU hne
  have hR := continuousOn_invSmul (c := c) (d := d) J hU hne
  have hRHS : ContinuousOn
      (fun r : ℝ => 2 * ((‖B (U r)‖ ^ 2 + ⟪J (U r), B (U r)⟫_ℝ) / r ^ 2)
        + ‖r⁻¹ • J (U r)‖ ^ 2) (uIcc c d) := (continuousOn_const.mul hQ).add hR
  have hpt : ∀ r ∈ Set.Icc c d,
      ‖r⁻¹ • B (U r)‖ ^ 2
        ≤ 2 * ((‖B (U r)‖ ^ 2 + ⟪J (U r), B (U r)⟫_ℝ) / r ^ 2) + ‖r⁻¹ • J (U r)‖ ^ 2 := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hc hr.1
    have hkey := norm_sq_le_two_form_add (J (U r)) (B (U r))
    have hnorm : ∀ x : E, ‖r⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / r ^ 2 := by
      intro x
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0)]
      field_simp
    rw [hnorm, hnorm, ← sub_nonneg]
    have hcollect :
        2 * ((‖B (U r)‖ ^ 2 + ⟪J (U r), B (U r)⟫_ℝ) / r ^ 2) + ‖J (U r)‖ ^ 2 / r ^ 2
            - ‖B (U r)‖ ^ 2 / r ^ 2
          = (2 * (‖B (U r)‖ ^ 2 + ⟪J (U r), B (U r)⟫_ℝ) + ‖J (U r)‖ ^ 2
              - ‖B (U r)‖ ^ 2) / r ^ 2 := by ring
    rw [hcollect]
    exact div_nonneg (by linarith) (by positivity)
  unfold Srad Qrad Rrad
  calc (∫ r in c..d, ‖r⁻¹ • B (U r)‖ ^ 2)
      ≤ ∫ r in c..d, (2 * ((‖B (U r)‖ ^ 2 + ⟪J (U r), B (U r)⟫_ℝ) / r ^ 2)
          + ‖r⁻¹ • J (U r)‖ ^ 2) :=
        intervalIntegral.integral_mono_on hcd hS.intervalIntegrable
          hRHS.intervalIntegrable hpt
    _ = 2 * (∫ r in c..d, (‖B (U r)‖ ^ 2 + ⟪J (U r), B (U r)⟫_ℝ) / r ^ 2)
          + ∫ r in c..d, ‖r⁻¹ • J (U r)‖ ^ 2 := by
        rw [intervalIntegral.integral_add (continuousOn_const.mul hQ).intervalIntegrable
          hR.intervalIntegrable, intervalIntegral.integral_const_mul]

/-- **C6. `S ≤ 4 E_rad`** — combining C5, C4, C1 and `Q ≥ 0`. -/
theorem srad_le_erad (hsym : SymmetricPair J B) (hform : AngularFormNonneg J B)
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) U) (hc : 0 < c) (hcd : c ≤ d)
    (hUc : U c = 0) (hUd : U d = 0) :
    Srad B U c d ≤ 4 * Erad J B U c d := by
  have h5 := srad_le (J := J) (B := B) (U := U) hU hc hcd
  have h4 := rrad_le_prad (J := J) (U := U) hU hc hcd hUc hUd
  have hQ := qrad_nonneg (J := J) (B := B) (U := U) hform hc hcd
  rw [erad_eq hsym hU hc hcd hUc hUd]
  linarith

/-! ## The conditional estimate -/

omit [CompleteSpace E] in
/-- **C7.** The graph-controlled term is bounded by `C_Z (S + R)`.
No sign hypothesis on `C_Z` is needed here: the pointwise bound already gives it. -/
theorem arad_le (hgraph : AngularGraphBound A J B CZ)
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) U) (hc : 0 < c) (hcd : c ≤ d) :
    Arad A U c d ≤ CZ * (Srad B U c d + Rrad J U c d) := by
  have hne : ∀ r ∈ uIcc c d, r ≠ 0 := KWCHalfLineHardy.ne_zero_of_mem hc hcd
  have hA := continuousOn_invSmul (c := c) (d := d) A hU hne
  have hS := continuousOn_invSmul (c := c) (d := d) B hU hne
  have hR := continuousOn_invSmul (c := c) (d := d) J hU hne
  have hRHS : ContinuousOn
      (fun r : ℝ => CZ * (‖r⁻¹ • B (U r)‖ ^ 2 + ‖r⁻¹ • J (U r)‖ ^ 2)) (uIcc c d) :=
    continuousOn_const.mul (hS.add hR)
  have hpt : ∀ r ∈ Set.Icc c d,
      ‖r⁻¹ • A (U r)‖ ^ 2 ≤ CZ * (‖r⁻¹ • B (U r)‖ ^ 2 + ‖r⁻¹ • J (U r)‖ ^ 2) := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hc hr.1
    have hnE : ∀ x : E, ‖r⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / r ^ 2 := by
      intro x
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0)]; field_simp
    have hnF : ∀ x : F, ‖r⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / r ^ 2 := by
      intro x
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0)]; field_simp
    rw [hnE, hnE, hnF, ← sub_nonneg]
    have hcollect :
        CZ * (‖B (U r)‖ ^ 2 / r ^ 2 + ‖J (U r)‖ ^ 2 / r ^ 2) - ‖A (U r)‖ ^ 2 / r ^ 2
          = (CZ * (‖B (U r)‖ ^ 2 + ‖J (U r)‖ ^ 2) - ‖A (U r)‖ ^ 2) / r ^ 2 := by ring
    rw [hcollect]
    exact div_nonneg (by linarith [hgraph (U r)]) (by positivity)
  unfold Arad Srad Rrad
  calc (∫ r in c..d, ‖r⁻¹ • A (U r)‖ ^ 2)
      ≤ ∫ r in c..d, CZ * (‖r⁻¹ • B (U r)‖ ^ 2 + ‖r⁻¹ • J (U r)‖ ^ 2) :=
        intervalIntegral.integral_mono_on hcd hA.intervalIntegrable hRHS.intervalIntegrable hpt
    _ = CZ * ((∫ r in c..d, ‖r⁻¹ • B (U r)‖ ^ 2) + ∫ r in c..d, ‖r⁻¹ • J (U r)‖ ^ 2) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add hS.intervalIntegrable hR.intervalIntegrable]

/-- **C8. The conditional radial estimate.**

`P + ∫ ‖A(U)/r‖² ≤ (1 + 8 C_Z) · E_rad`.

Constant check (done here, not taken on authority):
`S + R ≤ (2Q + R) + R = 2Q + 2R ≤ 2Q + 8P ≤ 8P + 8Q = 8 E_rad`,
the last step using `Q ≥ 0`; then `Arad ≤ C_Z (S+R) ≤ 8 C_Z E_rad` and `P ≤ E_rad`.
Given these steps `8` is sharp: the `P`-coefficient already forces `k ≥ 8`. -/
theorem radial_conditional_estimate
    (hsym : SymmetricPair J B) (hform : AngularFormNonneg J B)
    (hgraph : AngularGraphBound A J B CZ) (hCZ : 0 ≤ CZ)
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) U) (hc : 0 < c) (hcd : c ≤ d)
    (hUc : U c = 0) (hUd : U d = 0) :
    Prad J U c d + Arad A U c d ≤ (1 + 8 * CZ) * Erad J B U c d := by
  have hA := arad_le (A := A) (J := J) (B := B) (U := U) hgraph hU hc hcd
  have h5 := srad_le (J := J) (B := B) (U := U) hU hc hcd
  have h4 := rrad_le_prad (J := J) (U := U) hU hc hcd hUc hUd
  have hQ := qrad_nonneg (J := J) (B := B) (U := U) hform hc hcd
  have hE := erad_eq (J := J) (B := B) (U := U) hsym hU hc hcd hUc hUd
  have hSR : Srad B U c d + Rrad J U c d ≤ 8 * Erad J B U c d := by rw [hE]; linarith
  have hArad : Arad A U c d ≤ 8 * CZ * Erad J B U c d := by
    calc Arad A U c d ≤ CZ * (Srad B U c d + Rrad J U c d) := hA
      _ ≤ CZ * (8 * Erad J B U c d) := by
          exact mul_le_mul_of_nonneg_left hSR hCZ
      _ = 8 * CZ * Erad J B U c d := by ring
  have hP : Prad J U c d ≤ Erad J B U c d :=
    prad_le_erad hsym hform hU hc hcd hUc hUd
  nlinarith [hArad, hP]

end KWCRadialEstimate
