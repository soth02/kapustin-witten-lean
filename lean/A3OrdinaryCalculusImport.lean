import A3OrdinaryPatchFamily
import A3OrdinaryIteration
import A4NahmPhysicalConnection

noncomputable section
namespace KWA3OrdinaryCalculusImport
open KWTargetPerturbation KWTargetApproximation KWA3HolderSpace
open KWA3OrdinaryStep KWA3OrdinaryIteration KWA4NahmPhysicalConnection Set
open scoped ContDiff

/-- Named source-dependent ordinary calculus input, not a constructed Lean
parametrix. The reference is the actual standard Nahm field, the weight is
the actual iteration weight, and all FixedOrdinaryCalculus clauses remain
visible after unfolding: the same two linear maps, full-half-space domain
identity, source gain, and retained remainder gain.

Written source/application: analytic-applications-087/ORD_COMPATIBLE_PROJECTIONS.md
and conditional-validation-085/BOUNDARY_GATE.md. The compact-test/compact-source
projection choice is nonorthogonal. Ambient compact smooth cutoffs equal to
one on each inner patch supply the strict buffers by thresholding; no convexity
or filled-in root holes are required. No final boundary conclusion is a premise.
The guarded program range lies strictly in the published ordinary interval. -/
def OrdinaryCalculus (nu : ℝ) : Prop :=
  0<nu → nu<1/4 → ∀ Qstar : Set BoundaryPoint, IsCompact Qstar →
    ∀ Ω : ℕ→Set Point, ∀ N : ℕ,
      (∀ n, HeightPatch (Ω n) ∧ IsOpen (halfSpace \ Ω n) ∧
        ∀ p∈Ω n, boundaryPoint p∈Qstar) →
      (∀ n, Ω (n+1)⊆Ω n) →
      (∀ n, ∃ c : OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3),
        ContDiff ℝ (∞ : WithTop ℕ∞) c.chi ∧ HasCompactSupport c.chi ∧
        tsupport c.chi⊆{p | boundaryPoint p∈Qstar ∧ p 3≤1}) →
      Nonempty (FixedOrdinaryCalculus standardReference (-1+nu/2) (1/3) Ω N)

theorem ordinary_weight_elliptic (nu : ℝ) (hnu : 0<nu) (hhi : nu<1/4) :
    -1 < -1+nu/2 ∧ -1+nu/2 < 1 := by
  constructor <;> linarith

end KWA3OrdinaryCalculusImport
