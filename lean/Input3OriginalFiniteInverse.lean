import Input3OriginalPiX
import Input3ImageNormConsumer

open Set KWTargetPerturbation KWXprimeU1 KWFprime255 Input3ImageData Input3SourceCutoffs
open Input3FiniteDimg MWLitLprimeCLM775 MWLitCpackElaboration1201 MWLitL8CshellLeanTwin1192
open MWLitFiniteRangeApplication914 (IsFinX)
set_option autoImplicit false
noncomputable section
namespace Input3OriginalFiniteInverse

/-- The finite physical image identity for the original Xprime domain, independent of
any projector family as a hypothesis and for every admissible representative. -/
theorem image (u : Xprime) (hu : IsFinX u) (F : Point → KWFmu370.St)
    (hc : ContinuousOn F KWMW272.Slab) (hP : KWGraph545.PeriodicInterior 0 F) (hf : ImageEq F u)
    (p : Point) (hp : p ∈ KWMW268.Q0box 0) :
    action 0 (weighted F) p = chart u p ∧
      ∀ j : Fin 4, action j.succ (weighted F) p = RhoD (chart u) j p := by
  obtain ⟨PiX,hI2⟩ := Input3OriginalProjectors.exists_projectors
  exact Input3ImageNorm.finite_x_image PiX hI2 u hu F hc hP hf p hp

/-- Every finite original field has an actual physical source representative
that is inverted by the kernel on the whole open cell at once. -/
theorem inverse_on_image (u : Xprime) (hu : IsFinX u) :
    ∃ F : Point → KWFmu370.St, ContinuousOn F KWMW272.Slab ∧ KWGraph545.PeriodicInterior 0 F ∧
      ImageEq F u ∧ NN (weighted F) ≤ ‖Cpack1201‖ * ‖Lprime u‖ ∧
      ∀ p ∈ KWMW268.Q0box 0, action 0 (weighted F) p = chart u p ∧
        ∀ j : Fin 4, action j.succ (weighted F) p = RhoD (chart u) j p := by
  obtain ⟨F,hc,hP,he,_,_,_,hN⟩ := Input3ImageNorm.actual_inputs (LprimeLin u)
  exact ⟨F,hc,hP,he,hN,fun p hp => image u hu F hc hP he p hp⟩

/-- The continuous physical Lprime is injective on its genuine finite-frequency domain. -/
theorem injective_on_finite : Set.InjOn Lprime {u : Xprime | IsFinX u} := by
  intro u hu v hv he
  obtain ⟨F,hc,hP,hFu,_,hrows⟩ := inverse_on_image u hu
  have he' : LprimeLin v = LprimeLin u := he.symm
  have hFv : ImageEq F v := by
    change EqOn F (KWFmu387.TVq 0 KWFmu370.St (1/3) 0 (LprimeLin v).val.val) _
    rw [he']
    exact hFu
  apply MWLitInputChartDetermination891.xprime_eq_of_chart
  intro p hp
  exact ((hrows p hp).1).symm.trans (image v hv F hc hP hFv p hp).1

/-- The only remaining premise in this route to the catalogue L8 norm bound
is the uniform scalar bound on the actual five whole-cell Green operators. -/
theorem l8_of_c5 {B : ℝ} (hB : 0 ≤ B)
    (hc5 : ∀ H : Point → KWFmu370.St, ContinuousOn H KWMW272.Slab → KWGraph545.PeriodicInterior 0 H →
      (BddAbove (VSet H) ∧ BddAbove (HSet H)) → ∀ i : Fin 5, NN (action i H) ≤ B * NN H) :
    L8PropShell1192 (5 * ‖Cpack1201‖ * B) := by
  obtain ⟨PiX,hI2⟩ := Input3OriginalProjectors.exists_projectors
  exact Input3ImageNorm.l8prop_of_uniform_action PiX hI2 B hB hc5

end Input3OriginalFiniteInverse
