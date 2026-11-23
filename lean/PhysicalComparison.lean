import CompactScalarComparison
import WeakScalarComparison
import PhysicalAmplitudeContinuity
import GeneralPhysicalResidual

/-! Compact comparison with the actual logarithmic finite-root amplitude.
The barrier's regularity and residual sign are proved from its integral definition.
This does not extend comparison to an unbounded domain or a singular boundary. -/
noncomputable section
namespace KWPhysicalComparison
open KWCoordinateLaplacian KWPhysicalPairCoefficient KWGeneralSpatialDerivatives
open KWPhysicalAmplitudeContinuity Set
open scoped Topology

def W (centers : List (ℝ × ℝ)) (p : KWCoordinateLaplacian.Point) : ℝ :=
  Real.log (fullAmplitude centers p.1 p.2.1 p.2.2)

def Q (centers : List (ℝ × ℝ)) (p : KWCoordinateLaplacian.Point) : ℝ :=
  KWPhysicalJetGeometry.planarPotential centers p.1 p.2.1

/-- Actual local first and second jets provide the logarithmic slice regularity. -/
theorem sliceRegular1_log_of_jets (f g : ℝ → ℝ) (a d : ℝ)
    (hlocal : ∀ᶠ t in 𝓝 a, HasDerivAt f (g t) t ∧ f t ≠ 0)
    (hg : HasDerivAt g d a) : SliceRegular1 (fun t => Real.log (f t)) a := by
  exact ⟨hlocal.mono (fun t ht => (ht.1.log ht.2).differentiableAt),
    (KWLogResidual.hasDerivAt_deriv_log f g a d hlocal hg).differentiableAt⟩

theorem W_sliceRegular (centers : List (ℝ × ℝ)) (p : KWCoordinateLaplacian.Point)
    (hy : 0 < p.2.2) : SliceRegular (W centers) p := by
  have hx : ∀ᶠ t in 𝓝 p.1, HasDerivAt (fun t => fullAmplitude centers t p.2.1 p.2.2)
      (firstX centers t p.2.1 p.2.2) t ∧ fullAmplitude centers t p.2.1 p.2.2 ≠ 0 :=
    Filter.Eventually.of_forall (fun t => ⟨hasDerivAt_fullX centers t p.2.1 p.2.2 hy,
      ne_of_gt (fullAmplitude_positive centers t p.2.1 p.2.2 hy)⟩)
  have hw : ∀ᶠ t in 𝓝 p.2.1, HasDerivAt (fun t => fullAmplitude centers p.1 t p.2.2)
      (firstW centers p.1 t p.2.2) t ∧ fullAmplitude centers p.1 t p.2.2 ≠ 0 :=
    Filter.Eventually.of_forall (fun t => ⟨hasDerivAt_fullW centers p.1 t p.2.2 hy,
      ne_of_gt (fullAmplitude_positive centers p.1 t p.2.2 hy)⟩)
  have hpos : ∀ᶠ t in 𝓝 p.2.2, 0 < t := isOpen_Ioi.mem_nhds hy
  have hheight : ∀ᶠ t in 𝓝 p.2.2, HasDerivAt (fun t => fullAmplitude centers p.1 p.2.1 t)
      (firstY centers p.1 p.2.1 t) t ∧ fullAmplitude centers p.1 p.2.1 t ≠ 0 :=
    hpos.mono (fun t ht => ⟨hasDerivAt_fullY centers p.1 p.2.1 t ht,
      ne_of_gt (fullAmplitude_positive centers p.1 p.2.1 t ht)⟩)
  exact ⟨sliceRegular1_log_of_jets _ _ _ _ hx (hasDerivAt_firstX centers p.1 p.2.1 p.2.2 hy),
    sliceRegular1_log_of_jets _ _ _ _ hw (hasDerivAt_firstW centers p.1 p.2.1 p.2.2 hy),
    sliceRegular1_log_of_jets _ _ _ _ hheight (hasDerivAt_firstY centers p.1 p.2.1 p.2.2 hy)⟩

theorem W_continuousOn (centers : List (ℝ × ℝ)) :
    ContinuousOn (W centers) positiveHalfSpace := log_fullAmplitude_continuousOn centers

theorem Q_nonnegative (centers : List (ℝ × ℝ)) (p : KWCoordinateLaplacian.Point) :
    0 ≤ Q centers p := by
  unfold Q KWPhysicalJetGeometry.planarPotential
  exact Finset.prod_nonneg (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- This is definitional identification with the previously proved actual scalar residual. -/
theorem W_residual_eq (centers : List (ℝ × ℝ)) (p : KWCoordinateLaplacian.Point) :
    scalarResidual (Q centers) (W centers) p =
      KWGeneralPhysicalLog.logResidual centers p.1 p.2.1 p.2.2 := rfl

theorem W_residual_negative (centers : List (ℝ × ℝ))
    (i j : Fin centers.length) (hsep : centers[i.val] ≠ centers[j.val])
    (p : KWCoordinateLaplacian.Point) (hy : 0 < p.2.2) :
    scalarResidual (Q centers) (W centers) p < 0 := by
  rw [W_residual_eq]
  exact KWGeneralPhysicalResidual.logResidual_negative centers p.1 p.2.1 p.2.2 hy i j hsep

theorem W_residual_nonpositive (centers : List (ℝ × ℝ))
    (p : KWCoordinateLaplacian.Point) (hy : 0 < p.2.2) :
    scalarResidual (Q centers) (W centers) p ≤ 0 := by
  rw [W_residual_eq]
  exact KWGeneralPhysicalResidual.logResidual_nonpositive centers p.1 p.2.1 p.2.2 hy

/-- A subsolution lies below the explicit barrier on a compact interior set if
its boundary values do. The barrier's continuity, regularity, and strict sign
are discharged; only the candidate subsolution's hypotheses remain inputs. -/
theorem strict_compact_comparison (centers : List (ℝ × ℝ))
    (i j : Fin centers.length) (hsep : centers[i.val] ≠ centers[j.val])
    (K : Set KWCoordinateLaplacian.Point) (hK : IsCompact K)
    (hheight : K ⊆ positiveHalfSpace) (u : KWCoordinateLaplacian.Point → ℝ)
    (hu : ContinuousOn u K) (hureg : ∀ p ∈ interior K, SliceRegular u p)
    (hboundary : ∀ p ∈ K \ interior K, u p ≤ W centers p)
    (hsub : ∀ p ∈ interior K, 0 ≤ scalarResidual (Q centers) u p) :
    ∀ p ∈ K, u p ≤ W centers p := by
  apply KWCompactScalarComparison.strict_comparison K hK u (W centers) (Q centers) hu
    ((W_continuousOn centers).mono hheight) hureg
    (fun p hp => W_sliceRegular centers p (hheight (interior_subset hp)))
    hboundary (fun p _ => Q_nonnegative centers p) hsub
  intro p hp
  exact W_residual_negative centers i j hsep p (hheight (interior_subset hp))

/-- Compact upper comparison for every finite list, including empty lists and
coincident centers. No strict residual or center separation is assumed. -/
theorem compact_comparison (centers : List (ℝ × ℝ))
    (K : Set KWCoordinateLaplacian.Point) (hK : IsCompact K)
    (hheight : K ⊆ positiveHalfSpace) (u : KWCoordinateLaplacian.Point → ℝ)
    (hu : ContinuousOn u K) (hureg : ∀ p ∈ interior K, SliceRegular u p)
    (hboundary : ∀ p ∈ K \ interior K, u p ≤ W centers p)
    (hsub : ∀ p ∈ interior K, 0 ≤ scalarResidual (Q centers) u p) :
    ∀ p ∈ K, u p ≤ W centers p := by
  apply KWWeakScalarComparison.weak_comparison K hK u (W centers) (Q centers) hu
    ((W_continuousOn centers).mono hheight) hureg
    (fun p hp => W_sliceRegular centers p (hheight (interior_subset hp)))
    hboundary (fun p _ => Q_nonnegative centers p) hsub
  intro p hp
  exact W_residual_nonpositive centers p (hheight (interior_subset hp))

#print axioms W_sliceRegular
#print axioms W_residual_eq
#print axioms W_residual_negative
#print axioms strict_compact_comparison
#print axioms compact_comparison
end KWPhysicalComparison
