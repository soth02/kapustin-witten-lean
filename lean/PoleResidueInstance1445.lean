import ResidueCLM1434
import Input2CValueGenerator407
import Input2CValueGeneratorAnnihilator1432
import ResidueProjections

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269

namespace Input2PoleResidueInstance417

theorem pole_residue_branches
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (k : ℝ) :
    ∃ E h : CValue →L[ℝ] CValue,
      (∀ z : CValue, E z = Complex.I •
        KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 z)) ∧
      (∀ z : CValue, h z = -(Complex.I • gc z)) ∧
      ∃ P : ℝ → Bool → (CValue →L[ℝ] CValue),
        (∀ w ∈ ({0, 1, -1, 2, -2, 3, -3} : Finset ℝ), ∀ (s : Bool) (x : CValue),
          P w s (E ((-k) • x + h x)) = ((if s then (1 : ℝ) else -1) * (-k + w)) • P w s x) ∧
        (∀ x : CValue, ∑ w ∈ ({0, 1, -1, 2, -2, 3, -3} : Finset ℝ),
          (P w true x + P w false x) = x) := by
  classical
  obtain ⟨E, h, hE, hh, hEE, hEh, hnod⟩ :=
    Input2PoleResidueJoin408.pole_residue_clm_join D' hD' Ag hAg gc hgc
      (fun z => (Input2CValueGenerator407.cvalue_generator_commutes D' hD' Ag hAg gc hgc z).2.2.2)
      (fun z => Input2CValueGenerator407.cvalue_generator_annihilator D' hD' Ag hAg gc hgc z)
  obtain ⟨P, hP, hsum⟩ := Input2PoleResidue406.residue_projections E h hEE hEh
    ({0, 1, -1, 2, -2, 3, -3} : Finset ℝ) ⟨0, by simp⟩ hnod (-k)
  exact ⟨E, h, hE, hh, P, hP, hsum⟩

end Input2PoleResidueInstance417
