import RootPairIndexing

/-! The actual full-amplitude determinant at arbitrary distinct list positions.
All erasures preserve positions and multiplicities. No physical PDE identity is used. -/
noncomputable section
namespace KWPhysicalPairDeterminant
open MeasureTheory KWGeometryBounds KWPhysicalPairCoefficient KWPhysicalIntegralVariance
open KWPolarizedWeight KWIntervalVariance KWRootPairIndexing

/-- The remaining amplitude is height times the normalized zeroth moment. -/
theorem amplitude_eq_moment (rest : List (ℝ × ℝ)) (x w y : ℝ) :
    fullAmplitude rest x w y = y*a rest x w y := by
  unfold fullAmplitude a KWIntegralVariance.moment0
  ring

/-- Adjoining one distinguished root gives the linear pair moment formula. -/
theorem single_amplitude_eq (rest : List (ℝ × ℝ)) (x w y p q : ℝ) :
    fullAmplitude ((p,q)::rest) x w y =
      y*(radius x w y p q*a rest x w y+y*b rest x w y) := by
  obtain ⟨h0,h1,_⟩ := moment_integrability (physicalWeight rest x w y)
    (physicalWeight_continuous rest x w y).continuousOn
  have he : physicalWeight ((p,q)::rest) x w y =
      fun t => radius x w y p q*physicalWeight rest x w y t+
        y*(physicalWeight rest x w y t*t) := by
    funext t
    simp only [physicalWeight, productWeight, List.map_cons, List.prod_cons]
    ring
  unfold fullAmplitude
  rw [he, integral_add (h0.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul]
  unfold a b KWIntegralVariance.moment0 KWIntegralVariance.moment1
  simp only [id_eq]
  ring

/-- The two distinguished front factors have the actual moment polynomial amplitude. -/
theorem pair_amplitude_eq (rest : List (ℝ × ℝ)) (x w y p q u v : ℝ) :
    fullAmplitude ((p,q)::(u,v)::rest) x w y =
      KWMomentVariance.pairF (radius x w y p q) (radius x w y u v) y
        (a rest x w y) (b rest x w y) (c rest x w y) := by
  rw [← pairAmplitude_eq_full]
  obtain ⟨h0,h1,h2⟩ := moment_integrability (physicalWeight rest x w y)
    (physicalWeight_continuous rest x w y).continuousOn
  exact KWWeightedPairIntegral.F_eq_pairF intervalMeasure (physicalWeight rest x w y) id
    h0 h1 h2 _ _ _

/-- Actual amplitude values give the same determinant as the fixed-weight radius derivatives. -/
theorem front_determinant_identity (rest : List (ℝ × ℝ)) (x w y p q u v : ℝ) :
    fullAmplitude ((p,q)::(u,v)::rest) x w y * fullAmplitude rest x w y -
      fullAmplitude ((u,v)::rest) x w y * fullAmplitude ((p,q)::rest) x w y =
      y^4*(a rest x w y*c rest x w y-(b rest x w y)^2) := by
  rw [pair_amplitude_eq, amplitude_eq_moment, single_amplitude_eq, single_amplitude_eq]
  unfold KWMomentVariance.pairF
  ring

/-- Removing one selected occurrence leaves the other at the front up to permutation. -/
theorem erase_selected_perm {α : Type*} (l : List α) (i j : Fin l.length) (hne : i ≠ j) :
    (l[j.val]::remainingAt l i.val j.val).Perm (l.eraseIdx i.val) := by
  have hp := positions_to_front l i j hne
  have he : (l[i.val]::l[j.val]::remainingAt l i.val j.val)[0]? = l[i.val]? := by
    simp [List.getElem?_eq_getElem i.isLt]
  have h := hp.eraseIdx_of_getElem?_eq he
  simpa using h

/-- Exact variance identity for two arbitrary distinct positions in the full root list. -/
theorem determinant_identity_at (centers : List (ℝ × ℝ))
    (i j : Fin centers.length) (hne : i ≠ j) (x w y : ℝ) :
    fullAmplitude centers x w y * fullAmplitude (remainingAt centers i.val j.val) x w y -
      fullAmplitude (centers.eraseIdx i.val) x w y *
        fullAmplitude (centers.eraseIdx j.val) x w y =
      y^4*(a (remainingAt centers i.val j.val) x w y *
        c (remainingAt centers i.val j.val) x w y - (b (remainingAt centers i.val j.val) x w y)^2) := by
  have hi := fullAmplitude_perm (erase_selected_perm centers i j hne) x w y
  have hj := fullAmplitude_perm (erase_selected_perm centers j i hne.symm) x w y
  simp only [remainingAt, max_comm j.val i.val, min_comm j.val i.val] at hj
  rw [← fullAmplitude_perm (positions_to_front centers i j hne) x w y, ← hi, ← hj]
  exact front_determinant_identity _ x w y _ _ _ _

/-- Strict positivity of the full-amplitude jet determinant at arbitrary positions. -/
theorem determinant_positive_at (centers : List (ℝ × ℝ))
    (i j : Fin centers.length) (hne : i ≠ j) (x w y : ℝ) (hy : 0 < y) :
    0 < fullAmplitude centers x w y * fullAmplitude (remainingAt centers i.val j.val) x w y -
      fullAmplitude (centers.eraseIdx i.val) x w y * fullAmplitude (centers.eraseIdx j.val) x w y := by
  rw [determinant_identity_at centers i j hne]
  exact mul_pos (by positivity) (physical_moment_variance_positive _ x w y hy)

/-- Dividing the actual amplitude determinant by the two radii gives the existing pair coefficient. -/
theorem determinant_div_eq_coefficient (centers : List (ℝ × ℝ))
    (i j : Fin centers.length) (hne : i ≠ j) (x w y : ℝ) :
    (fullAmplitude centers x w y * fullAmplitude (remainingAt centers i.val j.val) x w y -
      fullAmplitude (centers.eraseIdx i.val) x w y * fullAmplitude (centers.eraseIdx j.val) x w y) /
        (radius x w y centers[i.val].1 centers[i.val].2 * radius x w y centers[j.val].1 centers[j.val].2) =
      coefficient (remainingAt centers i.val j.val) x w y
        (radius x w y centers[i.val].1 centers[i.val].2) (radius x w y centers[j.val].1 centers[j.val].2) := by
  rw [determinant_identity_at centers i j hne, coefficient_identity]

#print axioms amplitude_eq_moment
#print axioms single_amplitude_eq
#print axioms pair_amplitude_eq
#print axioms front_determinant_identity
#print axioms erase_selected_perm
#print axioms determinant_identity_at
#print axioms determinant_positive_at
#print axioms determinant_div_eq_coefficient
end KWPhysicalPairDeterminant
