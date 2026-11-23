import CCoreSupport

/-! # Gate A, parts 3–4 — the half-line radial statements

Every half-line integral here is a literal `volume.restrict (Set.Ioi 0)` set
integral.  Each is proved *equal* to the corresponding 006 finite-interval
integral, so the 006 theorems are **called**, never rederived, and the angular
hypotheses stay exposed.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace KWCHalfLineRadial

open MeasureTheory Set
open KWCRadialInterface KWCRadialQuadratic KWCRadialEstimate KWCCoreSupport
open scoped ContDiff Topology InnerProductSpace RealInnerProductSpace

variable {E G F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## The half-line energies -/

/-- `P∞ = ∫_{(0,∞)} ‖J U′‖²`. -/
def Pinf (J : G →L[ℝ] E) (U : ℝ → G) : ℝ := ∫ r in Set.Ioi (0:ℝ), ‖J (deriv U r)‖ ^ 2
/-- `Q∞ = ∫_{(0,∞)} (‖B U‖² + ⟪J U, B U⟫)/r²`. -/
def Qinf (J B : G →L[ℝ] E) (U : ℝ → G) : ℝ :=
  ∫ r in Set.Ioi (0:ℝ), (‖B (U r)‖ ^ 2 + ⟪J (U r), B (U r)⟫_ℝ) / r ^ 2
/-- `R∞ = ∫_{(0,∞)} ‖J U / r‖²`. -/
def Rinf (J : G →L[ℝ] E) (U : ℝ → G) : ℝ := ∫ r in Set.Ioi (0:ℝ), ‖r⁻¹ • J (U r)‖ ^ 2
/-- `E∞ = ∫_{(0,∞)} ‖J U′ + B U / r‖²`. -/
def Einf (J B : G →L[ℝ] E) (U : ℝ → G) : ℝ :=
  ∫ r in Set.Ioi (0:ℝ), ‖J (deriv U r) + r⁻¹ • B (U r)‖ ^ 2
/-- `A∞ = ∫_{(0,∞)} ‖A U / r‖²`. -/
def Ainf (A : G →L[ℝ] F) (U : ℝ → G) : ℝ := ∫ r in Set.Ioi (0:ℝ), ‖r⁻¹ • A (U r)‖ ^ 2

/-! ## A.3 — the half-line integrals *are* the interval integrals -/

variable {J B : G →L[ℝ] E} {A : G →L[ℝ] F} {U : ℝ → G} {c d : ℝ}

omit [CompleteSpace E] in
theorem Pinf_eq (hc : 0 < c) (hcd : c ≤ d) (hsub : tsupport U ⊆ Set.Ioo c d) :
    Pinf J U = Prad J U c d := by
  refine integral_Ioi_eq_intervalIntegral hc hcd (fun x hx => ?_)
  rw [deriv_zero_outside hsub hx]; simp

omit [CompleteSpace E] in
theorem Qinf_eq (hc : 0 < c) (hcd : c ≤ d) (hsub : tsupport U ⊆ Set.Ioo c d) :
    Qinf J B U = Qrad J B U c d := by
  refine integral_Ioi_eq_intervalIntegral hc hcd (fun x hx => ?_)
  rw [field_zero_outside hsub hx]; simp

omit [CompleteSpace E] in
theorem Rinf_eq (hc : 0 < c) (hcd : c ≤ d) (hsub : tsupport U ⊆ Set.Ioo c d) :
    Rinf J U = Rrad J U c d := by
  refine integral_Ioi_eq_intervalIntegral hc hcd (fun x hx => ?_)
  rw [field_zero_outside hsub hx]; simp

omit [CompleteSpace E] in
theorem Einf_eq (hc : 0 < c) (hcd : c ≤ d) (hsub : tsupport U ⊆ Set.Ioo c d) :
    Einf J B U = Erad J B U c d := by
  refine integral_Ioi_eq_intervalIntegral hc hcd (fun x hx => ?_)
  rw [field_zero_outside hsub hx, deriv_zero_outside hsub hx]; simp

theorem Ainf_eq (hc : 0 < c) (hcd : c ≤ d) (hsub : tsupport U ⊆ Set.Ioo c d) :
    Ainf A U = Arad A U c d := by
  refine integral_Ioi_eq_intervalIntegral hc hcd (fun x hx => ?_)
  rw [field_zero_outside hsub hx]; simp

/-! ## A.3 (b) — integrability of each half-line energy density -/

omit [CompleteSpace E] in
theorem integrableOn_Pinf (hU : CoreField U) (hc : 0 < c)
    (hsub : tsupport U ⊆ Set.Ioo c d) :
    IntegrableOn (fun r => ‖J (deriv U r)‖ ^ 2) (Set.Ioi (0:ℝ)) := by
  refine integrableOn_Ioi hc ?_ (fun x hx => by rw [deriv_zero_outside hsub hx]; simp)
  have : Continuous fun r => ‖J (deriv U r)‖ ^ 2 := by
    have hd : Continuous (deriv U) :=
      hU.contDiff.continuous_deriv (by simp)
    exact ((J.continuous.comp hd).norm).pow 2
  exact this.continuousOn

theorem integrableOn_Ainf (hU : CoreField U) (hc : 0 < c)
    (hsub : tsupport U ⊆ Set.Ioo c d) :
    IntegrableOn (fun r => ‖r⁻¹ • A (U r)‖ ^ 2) (Set.Ioi (0:ℝ)) := by
  refine integrableOn_Ioi hc ?_ (fun x hx => by rw [field_zero_outside hsub hx]; simp)
  have hne : ∀ x ∈ Set.Icc c d, x ≠ 0 := fun x hx => ne_of_gt (lt_of_lt_of_le hc hx.1)
  refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
  exact (continuousOn_id.inv₀ hne).smul (A.continuous.comp hU.contDiff.continuous).continuousOn

omit [CompleteSpace E] in
theorem integrableOn_Einf (hU : CoreField U) (hc : 0 < c)
    (hsub : tsupport U ⊆ Set.Ioo c d) :
    IntegrableOn (fun r => ‖J (deriv U r) + r⁻¹ • B (U r)‖ ^ 2) (Set.Ioi (0:ℝ)) := by
  refine integrableOn_Ioi hc ?_
    (fun x hx => by rw [field_zero_outside hsub hx, deriv_zero_outside hsub hx]; simp)
  have hne : ∀ x ∈ Set.Icc c d, x ≠ 0 := fun x hx => ne_of_gt (lt_of_lt_of_le hc hx.1)
  have hd : Continuous (deriv U) := hU.contDiff.continuous_deriv (by simp)
  refine ContinuousOn.pow (ContinuousOn.norm (ContinuousOn.add ?_ ?_)) 2
  · exact (J.continuous.comp hd).continuousOn
  · exact (continuousOn_id.inv₀ hne).smul (B.continuous.comp hU.contDiff.continuous).continuousOn

/-! ## A.4 — the 006 theorems, transported to the half line -/

/-- **The half-line radial identity.**  `E∞ = P∞ + Q∞`. -/
theorem halfline_radial_identity (hsym : SymmetricPair J B) (hU : CoreField U) :
    Einf J B U = Pinf J U + Qinf J B U := by
  obtain ⟨c, d, hc, hcd, hsub⟩ := hU.exists_interval
  rw [Einf_eq hc hcd.le hsub, Pinf_eq hc hcd.le hsub, Qinf_eq hc hcd.le hsub]
  exact erad_eq hsym hU.contDiff hc hcd.le (field_zero_left hsub) (field_zero_right hsub)

/-- **Half-line Hardy** for an `E`-valued core field, constant `4`.
This is 006's `hardy_smul`, not a new estimate. -/
theorem halfline_hardy {V : ℝ → E} (hV : CoreField V) :
    (∫ r in Set.Ioi (0:ℝ), ‖r⁻¹ • V r‖ ^ 2) ≤ 4 * ∫ r in Set.Ioi (0:ℝ), ‖deriv V r‖ ^ 2 := by
  obtain ⟨c, d, hc, hcd, hsub⟩ := hV.exists_interval
  have h1 : (∫ r in Set.Ioi (0:ℝ), ‖r⁻¹ • V r‖ ^ 2) = ∫ r in c..d, ‖r⁻¹ • V r‖ ^ 2 :=
    integral_Ioi_eq_intervalIntegral hc hcd.le
      (fun x hx => by rw [field_zero_outside hsub hx]; simp)
  have h2 : (∫ r in Set.Ioi (0:ℝ), ‖deriv V r‖ ^ 2) = ∫ r in c..d, ‖deriv V r‖ ^ 2 :=
    integral_Ioi_eq_intervalIntegral hc hcd.le
      (fun x hx => by rw [deriv_zero_outside hsub hx]; simp)
  rw [h1, h2]
  exact KWCRadialHardy.hardy_smul hV.contDiff hc hcd.le
    (field_zero_left hsub) (field_zero_right hsub)

/-- **The half-line radial-change identity.**  `∫ ‖V′ − V/r‖² = ∫ ‖V′‖²`.
This is the integrated identity Gate C's `P` transformation consumes. -/
theorem halfline_change_of_field {V : ℝ → E} (hV : CoreField V) :
    (∫ r in Set.Ioi (0:ℝ), ‖deriv V r - r⁻¹ • V r‖ ^ 2)
      = ∫ r in Set.Ioi (0:ℝ), ‖deriv V r‖ ^ 2 := by
  obtain ⟨c, d, hc, hcd, hsub⟩ := hV.exists_interval
  have h1 : (∫ r in Set.Ioi (0:ℝ), ‖deriv V r - r⁻¹ • V r‖ ^ 2)
      = ∫ r in c..d, ‖deriv V r - r⁻¹ • V r‖ ^ 2 :=
    integral_Ioi_eq_intervalIntegral hc hcd.le
      (fun x hx => by rw [field_zero_outside hsub hx, deriv_zero_outside hsub hx]; simp)
  have h2 : (∫ r in Set.Ioi (0:ℝ), ‖deriv V r‖ ^ 2) = ∫ r in c..d, ‖deriv V r‖ ^ 2 :=
    integral_Ioi_eq_intervalIntegral hc hcd.le
      (fun x hx => by rw [deriv_zero_outside hsub hx]; simp)
  rw [h1, h2]
  exact KWCRadialIdentity.radial_change_of_field hV.contDiff hc hcd.le
    (field_zero_left hsub) (field_zero_right hsub)

/-- **A.4 capstone — the half-line conditional estimate.**
Same constant `1 + 8 C_Z`, same three angular hypotheses, now on all of `(0,∞)`. -/
theorem halfline_conditional_estimate
    (hsym : SymmetricPair J B) (hform : AngularFormNonneg J B)
    (hgraph : AngularGraphBound A J B CZ) (hCZ : 0 ≤ CZ) (hU : CoreField U) :
    Pinf J U + Ainf A U ≤ (1 + 8 * CZ) * Einf J B U := by
  obtain ⟨c, d, hc, hcd, hsub⟩ := hU.exists_interval
  rw [Pinf_eq hc hcd.le hsub, Ainf_eq hc hcd.le hsub, Einf_eq hc hcd.le hsub]
  exact radial_conditional_estimate hsym hform hgraph hCZ hU.contDiff hc hcd.le
    (field_zero_left hsub) (field_zero_right hsub)

end KWCHalfLineRadial
