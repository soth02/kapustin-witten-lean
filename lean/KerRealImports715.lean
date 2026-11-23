import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic

/-!
Source-level predicates only. No analytic assertion is proved or postulated.
Parameters are the source objects specified in IMPORT-CERT.md, not universally
quantified replacement operators. In particular the spectral predicate is used
only at the m=2 Witten model and the compact-support completion H_S.
Constructing those objects and proving their identification is step-5 work.
-/
set_option autoImplicit false
noncomputable section
namespace KWKerRealImports715
universe u v
open Filter Set
open scoped Topology

/-- Taubes II.5.1, p29: eigenvectors in H_S, eigenvalues in [0,3/2]. -/
noncomputable def NoEigenvalues
    {H : Type u} {L : Type v} [Zero H] [AddCommGroup L] [Module ℝ L]
    (inclusion omega : H → L) : Prop :=
  ∀ (lam : ℝ), 0 ≤ lam → lam ≤ (3 / 2 : ℝ) →
    ∀ xi : H, omega xi = lam • inclusion xi → xi = 0

/-- I.2.8 at the source's four integral pairings, under I.2.7.
The source binding fixes control to the actual X bound; it is not discarded. -/
noncomputable def BochnerIntegral
    {H : Type u} (control : Prop)
    (qD qGrad qAd qX : H → H → ℝ) : Prop :=
  control → ∀ xi psi : H,
    qD xi psi = qGrad xi psi + qAd xi psi + qX xi psi

/-- II.2.5/12/13 on the smooth compact-support core, before completion.
energy = integral |nabla^S xi|^2, mass = integral |xi|^2,
hardy = integral |xi/tau|^2. Values are real integrals of integrable functions. -/
noncomputable def CoreAngularBounds
    {Core : Type u} (energy mass hardy : Core → ℝ) : Prop :=
  ∀ xi : Core, 2 * mass xi ≤ energy xi ∧ hardy xi ≤ 4 * energy xi

/-- p28: W bounded below and tau^2 |W| bounded. No positivity of W is asserted. -/
noncomputable def AngularPotentialBounds
    {S : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (tau : S → ℝ) (W : S → E →L[ℝ] E) : Prop :=
  (∃ c : ℝ, 0 ≤ c ∧ ∀ (p : S) (xi : E),
    -c * ‖xi‖ ^ 2 ≤ @inner ℝ E _ xi (W p xi)) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ p : S, (tau p) ^ 2 * ‖W p‖ ≤ C)

/-- The scalar Rellich sentence, p17 lines 38-42, as a sequential assertion.
H0 is the ordinary gradient completion on the open hemisphere, L0 its L2.
Covariant/vector-valued transport is a derived bridge, not part of this import. -/
noncomputable def HemisphereRellich
    {H0 : Type u} {L0 : Type v} [Norm H0] [TopologicalSpace L0]
    (inclusion : H0 → L0) : Prop :=
  ∀ seq : ℕ → H0, (∃ C : ℝ, ∀ n : ℕ, ‖seq n‖ ≤ C) →
    ∃ limit : L0, ∃ sub : ℕ → ℕ,
      StrictMono sub ∧ Tendsto (fun n => inclusion (seq (sub n))) atTop (𝓝 limit)

/-- II.4.4 on source test sections; invR is multiplication by 1/R.
The right factor U is retained. This is not an assertion about actual a>0 data. -/
noncomputable def RadialFactorization
    {Test : Type u} [Add Test]
    (Xi dR omega U invR : Test → Test) : Prop :=
  ∀ psi : Test, Xi psi = dR (U psi) + invR (omega (U psi))

/-- The source symmetry on the angular core (p24); closure is step-5 work. -/
noncomputable def OmegaSymmetric
    {H : Type u} {L : Type v} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (inclusion omega : H → L) : Prop :=
  ∀ xi eta : H,
    @inner ℝ L _ (omega xi) (inclusion eta) =
      @inner ℝ L _ (inclusion xi) (omega eta)

end KWKerRealImports715
