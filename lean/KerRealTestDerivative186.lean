import KerRealEvenSixHorizontalIBP1226

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealTestDerivative186
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

theorem test_deriv_admissible186 (test : (Fin 2 → ℝ) → ℝ)
    (ht : ContDiff ℝ (∞ : WithTop ℕ∞) test) (hc : HasCompactSupport test) :
    (ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun q : Fin 2 → ℝ => deriv (fun t : ℝ => test ![t,q 1]) (q 0)) ∧
      HasCompactSupport
        (fun q : Fin 2 → ℝ => deriv (fun t : ℝ => test ![t,q 1]) (q 0))) ∧
    (ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun q : Fin 2 → ℝ => deriv (fun t : ℝ => test ![q 0,t]) (q 1)) ∧
      HasCompactSupport
        (fun q : Fin 2 → ℝ => deriv (fun t : ℝ => test ![q 0,t]) (q 1))) := by
  -- ∂_j test = fderiv test · e_j : smooth (fderiv of a C^∞ map is C^∞, apply a constant vector)
  have hD : ContDiff ℝ (∞ : WithTop ℕ∞) (fderiv ℝ test) :=
    (contDiff_infty_iff_fderiv.mp ht).2
  have hsm : ∀ v : Fin 2 → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : Fin 2 → ℝ => fderiv ℝ test q v) :=
    fun v => hD.clm_apply contDiff_const
  -- and compactly supported (support of fderiv test ⊆ tsupport test)
  have hsp : ∀ v : Fin 2 → ℝ,
      HasCompactSupport (fun q : Fin 2 → ℝ => fderiv ℝ test q v) :=
    fun v => hc.fderiv_apply ℝ v
  -- the literal P3c derivative tests are these directional derivatives (supplier lemmas)
  have e0 : (fun q : Fin 2 → ℝ => deriv (fun t : ℝ => test ![t,q 1]) (q 0)) =
      fun q : Fin 2 → ℝ => fderiv ℝ test q (Pi.single 0 (1 : ℝ)) := by
    funext q
    rw [← KerRealEvenSixHorizontalIBP1226.update_deriv_eq test ht q 0]
    simp only [KerRealEvenSixHorizontalIBP1226.update0]
  have e1 : (fun q : Fin 2 → ℝ => deriv (fun t : ℝ => test ![q 0,t]) (q 1)) =
      fun q : Fin 2 → ℝ => fderiv ℝ test q (Pi.single 1 (1 : ℝ)) := by
    funext q
    rw [← KerRealEvenSixHorizontalIBP1226.update_deriv_eq test ht q 1]
    simp only [KerRealEvenSixHorizontalIBP1226.update1]
  rw [e0, e1]
  exact ⟨⟨hsm _, hsp _⟩, ⟨hsm _, hsp _⟩⟩

end KerRealTestDerivative186
