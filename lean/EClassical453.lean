import RLap453
set_option autoImplicit false
noncomputable section
namespace KWRLap453
open KWCoordinateLaplacian KWDataExist212 KWMinimumTarget KWTargetApproximation KWBarrier437

/-- S1 with the slice Laplacian replaced by classicalLap; everything else verbatim. -/
def S1Classical (d : Data) : Prop :=
  ∀ p ∈ scalarHalfSpace,
    classicalLap d.scalar p +
      KWPolynomialKWReconstruction.potential (roots d) p * Real.exp (-2*d.scalar p) = 0

/-- E (437) with S1 stated through classicalLap; smoothness and sandwich unchanged. -/
def EClassical : Prop := ∃ u : Point → ℝ,
  ScalarSmooth (withScalar u) ∧ S1Classical (withScalar u) ∧
  ∀ p, 0 < p.2.2 → scal p ≤ u p ∧ u p ≤ upper p

theorem isOpen_scalarHalfSpace : IsOpen scalarHalfSpace :=
  isOpen_lt continuous_const continuous_snd.snd

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  first
  | exact ENat.LEInfty.out
  | exact WithTop.coe_le_coe.2 le_top
  | norm_cast
  | simp

theorem lap_eq_classical_of_smooth (d : Data) (hm : ScalarSmooth d) {p : Point}
    (hp : p ∈ scalarHalfSpace) : laplacian d.scalar p = classicalLap d.scalar p :=
  (rlap isOpen_scalarHalfSpace (hm.of_le two_le_infty) hp).1

theorem S1_iff_S1Classical (d : Data) (hm : ScalarSmooth d) : S1 d ↔ S1Classical d := by
  unfold S1 S1Classical scalarResidual
  refine forall₂_congr fun p hp => ?_
  rw [lap_eq_classical_of_smooth d hm hp]

theorem E_of_EClassical (h : EClassical) : KWBarrier437.E := by
  rcases h with ⟨u, hm, h1, hs⟩
  exact ⟨u, hm, (S1_iff_S1Classical _ hm).2 h1, hs⟩

theorem EClassical_of_E (h : KWBarrier437.E) : EClassical := by
  rcases h with ⟨u, hm, h1, hs⟩
  exact ⟨u, hm, (S1_iff_S1Classical _ hm).1 h1, hs⟩

theorem E_iff_EClassical : KWBarrier437.E ↔ EClassical := ⟨EClassical_of_E, E_of_EClassical⟩

/-- Existential form first (L-09637e0cf53a). -/
theorem scalarData_of_EClassical (h : EClassical) : ∃ d : Data, ValidData d ∧ ScalarData d :=
  scalarData_consumer (E_of_EClassical h)

end KWRLap453
