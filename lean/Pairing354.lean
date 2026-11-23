import Algebra349

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace KWCorePairing349
open MeasureTheory KWSzaHtail258 KWSeamm280 KWHx608 KWHx612
open KWPairPrincipal314 KWPrincipalIBP345

/-- Integrability of each right principal scalar term, before summing integrals. -/
theorem principal_right_integrable (v w : testSpace) (j : Fin 3) :
    Integrable (fun x => ⟪v.val x, principal j (delta j w.val x)⟫_ℂ) muX := by
  have h : Integrable (fun x => ⟪v.val x, principal j (delta j w.val x)⟫_ℂ) := by
    simp only [inner_matrix]
    exact integrable_finset_sum _ (fun a _ => integrable_finset_sum _
      (fun s _ => weighted_right_integrable v w j a s))
  exact h.mono_measure Measure.restrict_le_self

/-- The left term is the negative of an integrable coefficient sum. -/
theorem principal_left_integrable (v w : testSpace) (j : Fin 3) :
    Integrable (fun x => ⟪principal j (delta j v.val x), w.val x⟫_ℂ) muX := by
  have h : Integrable (fun x => ⟪delta j v.val x, principal j (w.val x)⟫_ℂ) := by
    simp only [inner_matrix]
    exact integrable_finset_sum _ (fun a _ => integrable_finset_sum _
      (fun s _ => weighted_left_integrable v w j a s))
  have hr : Integrable (fun x => -⟪delta j v.val x, principal j (w.val x)⟫_ℂ) muX :=
    h.neg.mono_measure Measure.restrict_le_self
  simpa only [principal_skew] using hr

/-- Potential integrability follows by subtracting the already integrable principal sum. -/
theorem potential_left_integrable (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (v w : testSpace) :
    Integrable (fun x => ⟪KWPairPotential330.potential d x (v.val x), w.val x⟫_ℂ) muX := by
  have h := (KWPair312.left_integrable d hs v w).sub
    (integrable_finset_sum Finset.univ (fun j _ => principal_left_integrable v w j))
  have he : (fun x => ⟪KWPairPotential330.potential d x (v.val x), w.val x⟫_ℂ) =
      (fun x => ⟪action603 d v.val x, w.val x⟫_ℂ -
        ∑ j : Fin 3, ⟪principal j (delta j v.val x), w.val x⟫_ℂ) := by
    funext x
    rw [action_decomposition, inner_add_left, sum_inner, add_sub_cancel_right]
  rw [he]
  exact h

theorem potential_right_integrable (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (v w : testSpace) :
    Integrable (fun x => ⟪v.val x, KWPairPotential330.potential d x (w.val x)⟫_ℂ) muX := by
  have h := (KWPair312.right_integrable d hs v w).sub
    (integrable_finset_sum Finset.univ (fun j _ => principal_right_integrable v w j))
  have he : (fun x => ⟪v.val x, KWPairPotential330.potential d x (w.val x)⟫_ℂ) =
      (fun x => ⟪v.val x, action603 d w.val x⟫_ℂ -
        ∑ j : Fin 3, ⟪v.val x, principal j (delta j w.val x)⟫_ℂ) := by
    funext x
    rw [action_decomposition, inner_add_right, inner_sum, add_sub_cancel_right]
  rw [he]
  exact h

/-- Literal INPUT2-R5-CORE-PAIRING-Lean. No new analytic hypothesis. -/
theorem core_pairing (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (v w : testSpace) :
    (∫ x, ⟪action603 d v.val x, w.val x⟫_ℂ ∂muX) =
      ∫ x, ⟪v.val x, action603 d w.val x⟫_ℂ ∂muX := by
  simp_rw [action_decomposition, inner_add_left, inner_add_right, sum_inner, inner_sum]
  rw [integral_add (potential_left_integrable d hs v w)
      (integrable_finset_sum _ (fun j _ => principal_left_integrable v w j)),
    integral_add (potential_right_integrable d hs v w)
      (integrable_finset_sum _ (fun j _ => principal_right_integrable v w j)),
    integral_finset_sum _ (fun j _ => principal_left_integrable v w j),
    integral_finset_sum _ (fun j _ => principal_right_integrable v w j)]
  congr 1
  · exact integral_congr_ae (Filter.Eventually.of_forall
      (fun x => KWPairPotential330.actual_potential_symmetric d x (v.val x) (w.val x)))
  · exact Finset.sum_congr rfl (fun j _ => principal_pairing v w j)

/-- Both literal unsplit scalar products retain the accepted integrability binders. -/
theorem core_integrable (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (v w : testSpace) :
    Integrable (fun x => ⟪action603 d v.val x, w.val x⟫_ℂ) muX ∧
      Integrable (fun x => ⟪v.val x, action603 d w.val x⟫_ℂ) muX :=
  ⟨KWPair312.left_integrable d hs v w, KWPair312.right_integrable d hs v w⟩

/-- Surjective transport through the unchanged physical-domain equivalence. -/
theorem formal_adjoint (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) :
    (KWHx644.T_d d hs).IsFormalAdjoint (KWHx644.T_d d hs) := by
  intro a b
  obtain ⟨v, rfl⟩ := KWHx644.testEquiv.surjective a
  obtain ⟨w, rfl⟩ := KWHx644.testEquiv.surjective b
  rw [KWPair312.left_inner_rep, KWPair312.right_inner_rep]
  exact core_pairing d hs v w

/-- Density is already supplied by R5, rather than added as a new premise. -/
theorem le_adjoint (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) :
    KWHx644.T_d d hs ≤ LinearPMap.adjoint (KWHx644.T_d d hs) :=
  (formal_adjoint d hs).le_adjoint (KWHx644.T_d_dense d hs)

end KWCorePairing349
