import Descent387
/-! Job 387 (b)-(c): the quotient carrier `FmuQ = FmuSub ⧸ (ker TV ⊓ FmuSub)` with the descended norm,
`NormedAddCommGroup` and `NormedSpace ℝ`; completeness is the named target `FmuQBanach`.
`FmuQ` is a plain `def`, so the only topology on it is the norm topology (no quotient-topology diamond). -/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

namespace KWFmu387
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWFmu370

variable (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (gamma mu : ℝ)

/-- `ker TV ⊓ FmuSub`, as a submodule of the subtype `FmuSub`. -/
def Kq : Submodule ℝ (FmuSub k E gamma mu) := (LinearMap.ker (TV k E)).comap (FmuSub k E gamma mu).subtype

/-- (b) The quotient carrier `F_mu = FmuSub ⧸ (ker TV ⊓ FmuSub)`. -/
def FmuQ : Type _ := FmuSub k E gamma mu ⧸ Kq k E gamma mu

instance : AddCommGroup (FmuQ k E gamma mu) :=
  inferInstanceAs (AddCommGroup (FmuSub k E gamma mu ⧸ Kq k E gamma mu))

instance : Module ℝ (FmuQ k E gamma mu) :=
  inferInstanceAs (Module ℝ (FmuSub k E gamma mu ⧸ Kq k E gamma mu))

/-- Quotient map. -/
noncomputable def mkQ' : FmuSub k E gamma mu →ₗ[ℝ] FmuQ k E gamma mu := (Kq k E gamma mu).mkQ

/-- `TV` descended to the quotient. -/
def TVq : FmuQ k E gamma mu →ₗ[ℝ] (Point → E) :=
  (Kq k E gamma mu).liftQ ((TV k E).comp (FmuSub k E gamma mu).subtype) (fun _ hx => hx)

variable {k E gamma mu}

theorem TVq_mk (f : FmuSub k E gamma mu) : TVq k E gamma mu (mkQ' k E gamma mu f) = TV k E f := rfl

theorem mkQ'_surj (x : FmuQ k E gamma mu) : ∃ f, mkQ' k E gamma mu f = x :=
  Submodule.Quotient.mk_surjective _ x

theorem mkQ'_eq_zero (f : FmuSub k E gamma mu) : mkQ' k E gamma mu f = 0 ↔ TV k E f = 0 :=
  Submodule.Quotient.mk_eq_zero (Kq k E gamma mu)

variable (k E gamma mu)

/-- The descended norm, defined through `TVq` (well-defined by construction). -/
def qnorm (x : FmuQ k E gamma mu) : ℝ := c0Norm k gamma (fun p : Point => rS (p 3) ^ (-(mu - 1)) • TVq k E gamma mu x p)

variable {k E gamma mu}

/-- The descended norm of a class is `fmuNorm` of any representative. -/
theorem qnorm_mk (f : FmuSub k E gamma mu) : qnorm k E gamma mu (mkQ' k E gamma mu f) = fmuNorm k gamma mu (f : MPt k → E) := by
  unfold qnorm fmuNorm wt; rw [TVq_mk]

theorem qnorm_zero : qnorm k E gamma mu 0 = 0 := by
  rw [← map_zero (mkQ' k E gamma mu), qnorm_mk]; simpa using fmuNorm_zero (E := E) k gamma mu

theorem qnorm_add_le (x y : FmuQ k E gamma mu) :
    qnorm k E gamma mu (x + y) ≤ qnorm k E gamma mu x + qnorm k E gamma mu y := by
  obtain ⟨f, rfl⟩ := mkQ'_surj x; obtain ⟨g, rfl⟩ := mkQ'_surj y
  rw [← map_add, qnorm_mk, qnorm_mk, qnorm_mk, Submodule.coe_add]
  exact fmuNorm_add f.2 g.2

theorem qnorm_smul (c : ℝ) (x : FmuQ k E gamma mu) : qnorm k E gamma mu (c • x) = |c| * qnorm k E gamma mu x := by
  obtain ⟨f, rfl⟩ := mkQ'_surj x
  rw [← map_smul, qnorm_mk, qnorm_mk, Submodule.coe_smul]
  exact fmuNorm_smul k gamma mu c _

theorem qnorm_neg (x : FmuQ k E gamma mu) : qnorm k E gamma mu (-x) = qnorm k E gamma mu x := by
  rw [← neg_one_smul ℝ x, qnorm_smul, abs_neg, abs_one, one_mul]

theorem qnorm_eq_zero (x : FmuQ k E gamma mu) (h : qnorm k E gamma mu x = 0) : x = 0 := by
  obtain ⟨f, rfl⟩ := mkQ'_surj x
  rw [qnorm_mk] at h
  exact (mkQ'_eq_zero f).2 ((fmuNorm_eq_zero f.2).1 h)

/-- The descended functional as an `AddGroupNorm`. -/
def qNormG (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (gamma mu : ℝ) :
    AddGroupNorm (FmuQ k E gamma mu) where
  toFun := qnorm k E gamma mu
  map_zero' := qnorm_zero
  add_le' := qnorm_add_le
  neg' := qnorm_neg
  eq_zero_of_map_eq_zero' := qnorm_eq_zero

/-- (b) `NormedAddCommGroup` on the quotient carrier. -/
instance instNormedAddCommGroupFmuQ : NormedAddCommGroup (FmuQ k E gamma mu) :=
  (qNormG k E gamma mu).toNormedAddCommGroup

theorem norm_mk (f : FmuSub k E gamma mu) : ‖mkQ' k E gamma mu f‖ = fmuNorm k gamma mu (f : MPt k → E) := qnorm_mk f

/-- (b) `NormedSpace ℝ` on the quotient carrier. -/
instance instNormedSpaceFmuQ : NormedSpace ℝ (FmuQ k E gamma mu) where
  norm_smul_le c x := by
    show qnorm k E gamma mu (c • x) ≤ ‖c‖ * qnorm k E gamma mu x
    rw [qnorm_smul, Real.norm_eq_abs]

variable (k E gamma mu)

/-- (c) Named target: `F_mu` (quotient carrier) is Banach whenever `E` is. Not proved here. -/
def FmuQBanach : Prop := CompleteSpace E → CompleteSpace (FmuQ k E gamma mu)

end KWFmu387
