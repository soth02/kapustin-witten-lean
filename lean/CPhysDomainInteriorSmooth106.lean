import CPhysData
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysDomainInteriorSmooth106
theorem domain_extend_contDiffOn_interior
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    ContDiffOn ℝ (⊤ : ℕ∞) (KWCPhys363.extend g)
      (Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨F, hF, hFg⟩ := hg.1
  have hrec (h : KWCPhys363.Height) :
      KWCPhys363.reconstruction n g h 0 = g h := by
    funext i
    simp [KWCPhys363.reconstruction, KWCPhys363.mv, KWCPhys363.U,
      KWCPhys363.phase, Matrix.one_apply, apply_ite]
  have hsq : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun h : ℝ => Real.sqrt (1 - h ^ 2)) (Set.Ioo (0 : ℝ) 1) := by
    apply (contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt
    intro h hh
    have hp : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
    exact ne_of_gt hp
  have hcurve : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun h : ℝ => (![Real.sqrt (1 - h ^ 2), 0, h] : KWCPhys363.Cartesian))
      (Set.Ioo (0 : ℝ) 1) := by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · simpa using hsq
    · simpa using (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun _ : ℝ => (0 : ℝ)) (Set.Ioo (0 : ℝ) 1))
    · simpa using (contDiffOn_id : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun h : ℝ => h) (Set.Ioo (0 : ℝ) 1))
  have hmaps : Set.MapsTo
      (fun h : ℝ => (![Real.sqrt (1 - h ^ 2), 0, h] : KWCPhys363.Cartesian))
      (Set.Ioo (0 : ℝ) 1) KWCPhys363.positiveHeight := by
    intro h hh
    simpa [KWCPhys363.positiveHeight] using hh.1
  have hcomp := hF.comp hcurve hmaps
  apply hcomp.congr
  intro h hh
  have hh' : h ∈ Set.Ioc (0 : ℝ) 1 := ⟨hh.1, le_of_lt hh.2⟩
  have heq := hFg ⟨h, hh'⟩ 0
  rw [hrec] at heq
  simpa [KWCPhys363.extend, hh', KWCPhys363.spherePoint] using heq.symm
end CPhysDomainInteriorSmooth106
