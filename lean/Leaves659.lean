import Main
import HalfSpace651
/-! Job 659: Lean-route contract for ScalarData d -> HBar d.  Statements only (Prop-valued defs);
no leaf is proved here.  All objects are the literal accepted constants; the only local names are
the leaf Props themselves.  Coordinates: p : Point = (x, w, y) = (p.1, p.2.1, p.2.2). -/
set_option autoImplicit false
noncomputable section
namespace KWHBarRoute659
open KWCoordinateLaplacian KWTargetApproximation KWMinimumTarget KWRootL1eAdapter247 KWScalarEnd124

/-- L5 tuple transfer: the three coordinate systems read the same scalar (648 Step 0). -/
def L5 : Prop :=
  (∀ (d : Data) (x w y : ℝ), U3 d x w y = d.scalar (x, w, y)) ∧
  (∀ (d : Data) (p : KWTargetPerturbation.Point), U d p = d.scalar (p 1, p 2, p 3))

/-- L2 S2-bound (648 Step 1): the literal S2 witness M bounds h = U - u2 by B = M + log 4 on r >= 4a. -/
def L2 : Prop :=
  ∀ (d : Data) (M : ℝ), 0 < d.a → 0 ≤ M →
    (∀ p ∈ KWTargetPerturbation.halfSpace,
      |U d p - Real.log (p 3 * distanceProduct d p)| ≤ M) →
    ∀ p : Point, 0 < p.2.2 → 4 * d.a ≤ rad p.1 p.2.1 p.2.2 →
      |d.scalar p - u2 p.1 p.2.1 p.2.2| ≤ M + Real.log 4

/-- L1 S1-signs (648 Steps 2-3 + S1): continuity of v+-, and on the open exterior the
differences U - v+ and v- - U are slice-regular with nonnegative Laplacian on their positivity sets.
v+- = u2 +- (C/r - 3a^2/r^2). -/
def L1 : Prop :=
  ∀ (d : Data) (C : ℝ), ScalarData d → 0 < d.a → 4 * d.a ≤ C →
    ContinuousOn (fun q : Point => u2 q.1 q.2.1 q.2.2 +
        (C / rad q.1 q.2.1 q.2.2 - 3 * d.a ^ 2 / rad q.1 q.2.1 q.2.2 ^ 2))
      {p : Point | 0 < p.2.2 ∧ 0 < rad p.1 p.2.1 p.2.2} ∧
    ContinuousOn (fun q : Point => u2 q.1 q.2.1 q.2.2 -
        (C / rad q.1 q.2.1 q.2.2 - 3 * d.a ^ 2 / rad q.1 q.2.1 q.2.2 ^ 2))
      {p : Point | 0 < p.2.2 ∧ 0 < rad p.1 p.2.1 p.2.2} ∧
    ∀ p : Point, 0 < p.2.2 → 4 * d.a < rad p.1 p.2.1 p.2.2 →
      (u2 p.1 p.2.1 p.2.2 + (C / rad p.1 p.2.1 p.2.2 - 3 * d.a ^ 2 / rad p.1 p.2.1 p.2.2 ^ 2) < d.scalar p →
        SliceRegular (fun q : Point => d.scalar q - (u2 q.1 q.2.1 q.2.2 +
            (C / rad q.1 q.2.1 q.2.2 - 3 * d.a ^ 2 / rad q.1 q.2.1 q.2.2 ^ 2))) p ∧
        0 ≤ laplacian (fun q : Point => d.scalar q - (u2 q.1 q.2.1 q.2.2 +
            (C / rad q.1 q.2.1 q.2.2 - 3 * d.a ^ 2 / rad q.1 q.2.1 q.2.2 ^ 2))) p) ∧
      (d.scalar p < u2 p.1 p.2.1 p.2.2 - (C / rad p.1 p.2.1 p.2.2 - 3 * d.a ^ 2 / rad p.1 p.2.1 p.2.2 ^ 2) →
        SliceRegular (fun q : Point => (u2 q.1 q.2.1 q.2.2 -
            (C / rad q.1 q.2.1 q.2.2 - 3 * d.a ^ 2 / rad q.1 q.2.1 q.2.2 ^ 2)) - d.scalar q) p ∧
        0 ≤ laplacian (fun q : Point => (u2 q.1 q.2.1 q.2.2 -
            (C / rad q.1 q.2.1 q.2.2 - 3 * d.a ^ 2 / rad q.1 q.2.1 q.2.2 ^ 2)) - d.scalar q) p)

/-- L3 S3 boundary values and corner (648 Step 4, plus the r = R0 face from Steps 1-2): with
C = 4a(M + log 4 + 1), near every point of the planar face {y = 0} and of the sphere r = 4a
(the corner y = 0, r = 4a belongs to both), both differences are strictly negative on the exterior. -/
def L3 : Prop :=
  ∀ (d : Data) (M : ℝ), ScalarData d → 0 < d.a → 0 ≤ M →
    (∀ p ∈ KWTargetPerturbation.halfSpace,
      |U d p - Real.log (p 3 * distanceProduct d p)| ≤ M) →
    ∀ q : Point, (q.2.2 = 0 ∨ rad q.1 q.2.1 q.2.2 = 4 * d.a) →
      ∀ᶠ p in nhds q, 0 < p.2.2 → 4 * d.a ≤ rad p.1 p.2.1 p.2.2 →
        d.scalar p - (u2 p.1 p.2.1 p.2.2 + (4 * d.a * (M + Real.log 4 + 1) / rad p.1 p.2.1 p.2.2
          - 3 * d.a ^ 2 / rad p.1 p.2.1 p.2.2 ^ 2)) < 0 ∧
        (u2 p.1 p.2.1 p.2.2 - (4 * d.a * (M + Real.log 4 + 1) / rad p.1 p.2.1 p.2.2
          - 3 * d.a ^ 2 / rad p.1 p.2.1 p.2.2 ^ 2)) - d.scalar p < 0

/-- L4 exterior extension by the positive part: turns exterior data into the five hypotheses of
A1 = KWComparison651.bounded_halfSpace_nonpositive for W, and W dominates f on the exterior. -/
def L4 : Prop :=
  ∀ (f : Point → ℝ) (R₀ : ℝ), 0 < R₀ →
    ContinuousOn f {p : Point | 0 < p.2.2 ∧ R₀ ≤ rad p.1 p.2.1 p.2.2} →
    (∃ B : ℝ, ∀ p : Point, 0 < p.2.2 → R₀ ≤ rad p.1 p.2.1 p.2.2 → f p ≤ B) →
    (∀ q : Point, (q.2.2 = 0 ∨ rad q.1 q.2.1 q.2.2 = R₀) →
      ∀ᶠ p in nhds q, 0 < p.2.2 → R₀ ≤ rad p.1 p.2.1 p.2.2 → f p < 0) →
    (∀ p : Point, 0 < p.2.2 → R₀ < rad p.1 p.2.1 p.2.2 → 0 < f p →
      SliceRegular f p ∧ 0 ≤ laplacian f p) →
    ContinuousOn (fun p : Point => if 0 < p.2.2 ∧ R₀ ≤ rad p.1 p.2.1 p.2.2 then max (f p) 0 else 0)
        {p : Point | 0 ≤ p.2.2} ∧
      (∃ B : ℝ, ∀ p : Point, 0 ≤ p.2.2 →
        (if 0 < p.2.2 ∧ R₀ ≤ rad p.1 p.2.1 p.2.2 then max (f p) 0 else 0) ≤ B) ∧
      (∀ p : Point, p.2.2 = 0 →
        (if 0 < p.2.2 ∧ R₀ ≤ rad p.1 p.2.1 p.2.2 then max (f p) 0 else 0) ≤ 0) ∧
      (∀ p : Point, 0 < p.2.2 →
        0 < (if 0 < p.2.2 ∧ R₀ ≤ rad p.1 p.2.1 p.2.2 then max (f p) 0 else 0) →
        SliceRegular (fun p : Point => if 0 < p.2.2 ∧ R₀ ≤ rad p.1 p.2.1 p.2.2 then max (f p) 0 else 0) p) ∧
      (∀ p : Point, 0 < p.2.2 →
        0 < (if 0 < p.2.2 ∧ R₀ ≤ rad p.1 p.2.1 p.2.2 then max (f p) 0 else 0) →
        0 ≤ laplacian (fun p : Point => if 0 < p.2.2 ∧ R₀ ≤ rad p.1 p.2.1 p.2.2 then max (f p) 0 else 0) p) ∧
      (∀ p : Point, 0 < p.2.2 → R₀ ≤ rad p.1 p.2.1 p.2.2 →
        f p ≤ (if 0 < p.2.2 ∧ R₀ ≤ rad p.1 p.2.1 p.2.2 then max (f p) 0 else 0))

/-- L6 assembly, at the literal consumer type of hgrad_of_hBar's HBar binder. -/
def L6 : Prop := ∀ d : Data, ValidData d → ScalarData d → HBar d

/-- The contract: the leaves and A1 give L6 (A1 is an accepted theorem, so it is not a premise). -/
def Contract : Prop := L1 → L2 → L3 → L4 → L5 → L6

end KWHBarRoute659
