import CCoreSupport

/-! # Gate B — exact cone conjugation, including the `I/r` term

The frozen convention.  The **original** field operator carries `I/r`:

  `Hcone(w)(r) = Γ (J w′(r) + r⁻¹ • (J w(r) + B w(r)))`

and the **conjugated** operator, acting on `U(r) = r • w(r)`, does not:

  `Htilde(U)(r) = Γ (J U′(r) + r⁻¹ • B U(r))`.

The relation `Htilde(U) = r • Hcone(w)` is **derived** from the product rule and
continuous linearity.  It is not assumed as an operator-match premise.

`Γ` is an arbitrary real linear isometry of the angular space.  Only its isometry
is used; no self-adjointness and no Clifford relation is imported, because no
statement here consumes one.  Its actual KW realization remains an obligation.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace KWCConeTransport

open MeasureTheory Set Function KWCCoreSupport
open scoped ContDiff Topology

variable {E G : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The cone substitution `U(r) = r • w(r)`, as an actual construction. -/
def Ucone (w : ℝ → G) : ℝ → G := fun r => r • w r

/-- The **original** cone operator, with the `I/r` term. -/
def Hcone (Γ : E →ₗᵢ[ℝ] E) (J B : G →L[ℝ] E) (w : ℝ → G) : ℝ → E :=
  fun r => Γ (J (deriv w r) + r⁻¹ • (J (w r) + B (w r)))

/-- The **conjugated** operator, acting on the transformed field. -/
def Htilde (Γ : E →ₗᵢ[ℝ] E) (J B : G →L[ℝ] E) (U : ℝ → G) : ℝ → E :=
  fun r => Γ (J (deriv U r) + r⁻¹ • B (U r))

variable {w : ℝ → G} {r : ℝ}

/-! ## B.1 — the transformed field is again a core field -/

theorem Ucone_smooth (hw : ContDiff ℝ (∞ : WithTop ℕ∞) w) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (Ucone w) :=
  contDiff_id.smul hw

theorem support_Ucone_subset (w : ℝ → G) : Function.support (Ucone w) ⊆ Function.support w := by
  intro x hx
  by_contra hns
  rw [Function.nmem_support] at hns
  exact hx (by simp [Ucone, hns])

theorem tsupport_Ucone_subset (w : ℝ → G) : tsupport (Ucone w) ⊆ tsupport w :=
  closure_minimal ((support_Ucone_subset w).trans subset_closure) isClosed_closure

/-- **B.1.**  `U = r • w` is a core field whenever `w` is. -/
theorem Ucone_core (hw : CoreField w) : CoreField (Ucone w) :=
  ⟨Ucone_smooth hw.contDiff,
   hw.hasCompactSupport.mono' (support_Ucone_subset w |>.trans subset_closure),
   (tsupport_Ucone_subset w).trans hw.tsupport_subset⟩

/-! ## B.2 — the derivative of the transformed field -/

theorem hasDerivAt_Ucone (hw : ContDiff ℝ (∞ : WithTop ℕ∞) w) (r : ℝ) :
    HasDerivAt (Ucone w) (r • deriv w r + w r) r := by
  have hid : HasDerivAt (fun s : ℝ => s) (1:ℝ) r := hasDerivAt_id r
  have hwd : HasDerivAt w (deriv w r) r := KWCRadialInterface.hasDerivAt_of_contDiff hw r
  simpa using hid.smul hwd

/-- **B.2.**  `U′(r) = r • w′(r) + w(r)`, derived from the product rule. -/
theorem deriv_Ucone (hw : ContDiff ℝ (∞ : WithTop ℕ∞) w) (r : ℝ) :
    deriv (Ucone w) r = r • deriv w r + w r :=
  (hasDerivAt_Ucone hw r).deriv

/-- **B.3.**  `r⁻¹ • U(r) = w(r)` for positive `r`.  No global smoothness of an
inverse-radius quotient is used or needed. -/
theorem inv_smul_Ucone (hr : 0 < r) (w : ℝ → G) : r⁻¹ • Ucone w r = w r := by
  rw [Ucone, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]

/-! ## B.4 — the pointwise conjugation identity -/

omit [CompleteSpace E] in
/-- **B.4.**  `Htilde(U)(r) = r • Hcone(w)(r)` for `r > 0`, where `U = r • w`.
Derived from `deriv_Ucone` and continuous linearity, not assumed. -/
theorem htilde_eq_smul_hcone (Γ : E →ₗᵢ[ℝ] E) (J B : G →L[ℝ] E)
    (hw : ContDiff ℝ (∞ : WithTop ℕ∞) w) (hr : 0 < r) :
    Htilde Γ J B (Ucone w) r = r • Hcone Γ J B w r := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hcancel : ∀ x : E, r⁻¹ • (r • x) = x := by
    intro x; rw [smul_smul, inv_mul_cancel₀ hr0, one_smul]
  have hcancel' : ∀ x : E, r • (r⁻¹ • x) = x := by
    intro x; rw [smul_smul, mul_inv_cancel₀ hr0, one_smul]
  have hU : Ucone w r = r • w r := rfl
  have e1 : J (r • deriv w r + w r) = r • J (deriv w r) + J (w r) := by
    rw [map_add, map_smul]
  have e2 : (r⁻¹ : ℝ) • B (r • w r) = B (w r) := by
    rw [map_smul]; exact hcancel _
  have e3 : r • Γ (J (deriv w r) + r⁻¹ • (J (w r) + B (w r)))
      = Γ (r • J (deriv w r) + (J (w r) + B (w r))) := by
    rw [← Γ.map_smul, smul_add, hcancel']
  show Γ (J (deriv (Ucone w) r) + r⁻¹ • B (Ucone w r))
      = r • Γ (J (deriv w r) + r⁻¹ • (J (w r) + B (w r)))
  rw [deriv_Ucone hw r, hU, e1, e2, e3]
  congr 1
  abel

omit [CompleteSpace E] in
/-- The isometry drops out of every norm identity. -/
theorem norm_Htilde (Γ : E →ₗᵢ[ℝ] E) (J B : G →L[ℝ] E) (U : ℝ → G) (r : ℝ) :
    ‖Htilde Γ J B U r‖ = ‖J (deriv U r) + r⁻¹ • B (U r)‖ := Γ.norm_map _

omit [CompleteSpace E] in
/-- **B.4 (norm form).**  `‖Htilde(U)(r)‖ = r ‖Hcone(w)(r)‖` for `r > 0`. -/
theorem norm_htilde_eq (Γ : E →ₗᵢ[ℝ] E) (J B : G →L[ℝ] E)
    (hw : ContDiff ℝ (∞ : WithTop ℕ∞) w) (hr : 0 < r) :
    ‖Htilde Γ J B (Ucone w) r‖ = r * ‖Hcone Γ J B w r‖ := by
  rw [htilde_eq_smul_hcone Γ J B hw hr, norm_smul, Real.norm_eq_abs, abs_of_pos hr]

end KWCConeTransport
