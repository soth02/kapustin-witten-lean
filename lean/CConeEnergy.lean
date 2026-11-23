import CHalfLineRadial
import CConeTransport

/-! # Gate C — weighted radial energy and the cone-core consumer

All integrals are over `r ∈ (0,∞)` with `dr`.  The `r²` weight is the literal
radial Jacobian algebra; it is **not** a proof that a Cartesian half-space integral
equals a spherical one, and `A` is **not** shown to realize the angular derivatives
or the `y⁻¹` term of `E₃`.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace KWCConeEnergy

open MeasureTheory Set
open KWCRadialInterface KWCRadialQuadratic KWCRadialEstimate KWCCoreSupport
open KWCHalfLineRadial KWCConeTransport
open scoped ContDiff Topology InnerProductSpace RealInnerProductSpace

variable {E G F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The weighted cone operator energy `∫ r² ‖Hcone(w)‖²`. -/
def ConeEnergy (Γ : E →ₗᵢ[ℝ] E) (J B : G →L[ℝ] E) (w : ℝ → G) : ℝ :=
  ∫ r in Set.Ioi (0:ℝ), r ^ 2 * ‖Hcone Γ J B w r‖ ^ 2
/-- The weighted radial-derivative energy `∫ r² ‖J w′‖²`. -/
def ConeDeriv (J : G →L[ℝ] E) (w : ℝ → G) : ℝ :=
  ∫ r in Set.Ioi (0:ℝ), r ^ 2 * ‖J (deriv w r)‖ ^ 2
/-- The unweighted graph term `∫ ‖A w‖²`. -/
def ConeGraph (A : G →L[ℝ] F) (w : ℝ → G) : ℝ :=
  ∫ r in Set.Ioi (0:ℝ), ‖A (w r)‖ ^ 2

variable {Γ : E →ₗᵢ[ℝ] E} {J B : G →L[ℝ] E} {A : G →L[ℝ] F} {w : ℝ → G} {CZ : ℝ}

/-! ## C.1 — the weighted operator energy is the conjugated half-line energy -/

omit [CompleteSpace E] in
/-- **C.1.**  `∫ r² ‖Hcone(w)‖² = E∞(U)` with `U = r • w`.  Pointwise, from the
Gate B conjugation and the isometry of `Γ`. -/
theorem coneEnergy_eq (hw : CoreField w) : ConeEnergy Γ J B w = Einf J B (Ucone w) := by
  unfold ConeEnergy Einf
  refine (setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)).symm
  have hr0 : (0:ℝ) < r := hr
  have h1 : ‖J (deriv (Ucone w) r) + r⁻¹ • B (Ucone w r)‖ = ‖Htilde Γ J B (Ucone w) r‖ :=
    (norm_Htilde Γ J B (Ucone w) r).symm
  rw [h1, norm_htilde_eq Γ J B hw.contDiff hr0, mul_pow]

/-! ## C.2 — the graph term -/

omit [CompleteSpace E] in
/-- **C.2.**  `∫ ‖A(w)‖² = A∞(U)`.  Pointwise, from `r⁻¹ • A(r • w) = A(w)`;
no core hypothesis is consumed. -/
theorem coneGraph_eq (w : ℝ → G) : ConeGraph A w = Ainf A (Ucone w) := by
  unfold ConeGraph Ainf
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  have hr0 : (0:ℝ) < r := hr
  rw [show Ucone w r = r • w r from rfl, map_smul, smul_smul,
    inv_mul_cancel₀ (ne_of_gt hr0), one_smul]

/-! ## C.3 — the derivative term: an *integrated* identity

This is **not** a pointwise equality.  It is Gate A's half-line radial-change
identity applied to `V = J ∘ U`, and nothing else. -/

/-- **C.3.**  `∫ r² ‖J w′‖² = P∞(U)`. -/
theorem coneDeriv_eq (hw : CoreField w) : ConeDeriv J w = Pinf J (Ucone w) := by
  have hUs : ContDiff ℝ (∞ : WithTop ℕ∞) (Ucone w) := Ucone_smooth hw.contDiff
  have hVcore : CoreField (fun r => J (Ucone w r)) := CoreField.comp_clm J (Ucone_core hw)
  have hderiv : ∀ r : ℝ, deriv (fun s => J (Ucone w s)) r = J (deriv (Ucone w) r) :=
    fun r => KWCRadialEstimate.deriv_comp_clm J hUs r
  have hchange := halfline_change_of_field hVcore
  have hR : (∫ r in Set.Ioi (0:ℝ), ‖deriv (fun s => J (Ucone w s)) r‖ ^ 2)
      = Pinf J (Ucone w) := by
    unfold Pinf
    exact setIntegral_congr_fun measurableSet_Ioi (fun r _ => by rw [hderiv r])
  have hL : (∫ r in Set.Ioi (0:ℝ),
        ‖deriv (fun s => J (Ucone w s)) r - r⁻¹ • (fun s => J (Ucone w s)) r‖ ^ 2)
      = ConeDeriv J w := by
    unfold ConeDeriv
    refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    have hr0 : (0:ℝ) < r := hr
    have e1 : (fun s => J (Ucone w s)) r = r • J (w r) := by
      show J (Ucone w r) = r • J (w r)
      rw [show Ucone w r = r • w r from rfl, map_smul]
    have e2 : r⁻¹ • (fun s => J (Ucone w s)) r = J (w r) := by
      rw [e1, smul_smul, inv_mul_cancel₀ (ne_of_gt hr0), one_smul]
    have e3 : deriv (fun s => J (Ucone w s)) r = r • J (deriv w r) + J (w r) := by
      rw [hderiv r, deriv_Ucone hw.contDiff r, map_add, map_smul]
    rw [e2, e3, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, mul_pow]
  rw [← hL, hchange, hR]

/-! ## Integrability of the two left-hand densities -/

omit [CompleteSpace E] in
theorem integrableOn_coneDeriv (hw : CoreField w) :
    IntegrableOn (fun r => r ^ 2 * ‖J (deriv w r)‖ ^ 2) (Set.Ioi (0:ℝ)) := by
  obtain ⟨c, d, hc, hcd, hsub⟩ := hw.exists_interval
  refine integrableOn_Ioi hc ?_ (fun x hx => by rw [deriv_zero_outside hsub hx]; simp)
  have hd : Continuous (deriv w) := hw.contDiff.continuous_deriv (by simp)
  exact (((continuous_id.pow 2)).mul (((J.continuous.comp hd).norm).pow 2)).continuousOn

theorem integrableOn_coneGraph (hw : CoreField w) :
    IntegrableOn (fun r => ‖A (w r)‖ ^ 2) (Set.Ioi (0:ℝ)) := by
  obtain ⟨c, d, hc, hcd, hsub⟩ := hw.exists_interval
  refine integrableOn_Ioi hc ?_ (fun x hx => by rw [field_zero_outside hsub hx]; simp)
  exact (((A.continuous.comp hw.contDiff.continuous).norm).pow 2).continuousOn

/-! ## The cone-core consumer -/

/-- **Gate C capstone — the literal cone-core estimate.**

`∫ [ r² ‖J w′(r)‖² + ‖A w(r)‖² ] ≤ (1 + 8 C_Z) ∫ r² ‖Hcone(w)(r)‖²`

over `r ∈ (0,∞)`.  Consumed assumptions, exactly: core membership of `w`,
`SymmetricPair J B`, `AngularFormNonneg J B`, `AngularGraphBound A J B C_Z`,
`0 ≤ C_Z`, and the stated type/isometry structures.  No new predicate is
introduced and the inequality is not a premise of its own constructor. -/
theorem cone_core_estimate
    (hsym : SymmetricPair J B) (hform : AngularFormNonneg J B)
    (hgraph : AngularGraphBound A J B CZ) (hCZ : 0 ≤ CZ) (hw : CoreField w) :
    (∫ r in Set.Ioi (0:ℝ), (r ^ 2 * ‖J (deriv w r)‖ ^ 2 + ‖A (w r)‖ ^ 2))
      ≤ (1 + 8 * CZ) * ∫ r in Set.Ioi (0:ℝ), r ^ 2 * ‖Hcone Γ J B w r‖ ^ 2 := by
  have hsplit : (∫ r in Set.Ioi (0:ℝ), (r ^ 2 * ‖J (deriv w r)‖ ^ 2 + ‖A (w r)‖ ^ 2))
      = ConeDeriv J w + ConeGraph A w :=
    integral_add (integrableOn_coneDeriv hw) (integrableOn_coneGraph hw)
  have hE : (∫ r in Set.Ioi (0:ℝ), r ^ 2 * ‖Hcone Γ J B w r‖ ^ 2) = ConeEnergy Γ J B w := rfl
  rw [hsplit, hE, coneDeriv_eq hw, coneGraph_eq w, coneEnergy_eq (Γ := Γ) hw]
  exact halfline_conditional_estimate hsym hform hgraph hCZ (Ucone_core hw)

end KWCConeEnergy
