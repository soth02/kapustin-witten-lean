import Witness257
-- Review 257 (reviewer-owned): the concrete realization T257 is 1-periodic in x_0, so the accepted
-- consumer predicate KWFinal233.GLAt at D257 forces every admissible correction to be x_0-periodic on halfSpace.
noncomputable section
open Set

namespace KWMW257Review
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW257

/-- Unit tangential shift in `x_0`. -/
noncomputable def e0 : Point := fun i => if i = 0 then (1 : ℝ) else 0
noncomputable def sh (p : Point) : Point := fun i => p i + e0 i

theorem coe_shift (a : ℝ) (i : Fin 4) :
    (((a + e0 i : ℝ)) : AddCircle (1 : ℝ)) = (a : AddCircle (1 : ℝ)) := by
  by_cases hi : i = 0
  · simp [e0, hi, AddCircle.coe_add_period]
  · simp [e0, hi]

theorem shift3 (p : Point) : sh p 3 = p 3 := by
  simp [sh, e0]

/-- The realization is 1-periodic in `x_0` on all of `Point`. -/
theorem T257_periodic (v : MState) (p : Point) :
    T257 v (sh p) = T257 v p := by
  simp only [T257, TV, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : p 3 ∈ Icc (0 : ℝ) 4
  · have h' : (sh p) 3 ∈ Icc (0 : ℝ) 4 := by rw [shift3]; exact h
    rw [dif_pos h, dif_pos h']
    congr 1
    unfold proj
    refine Prod.ext ?_ (Subtype.ext (shift3 p))
    funext j
    exact coe_shift _ _
  · have h' : (sh p) 3 ∉ Icc (0 : ℝ) 4 := by rw [shift3]; exact h
    rw [dif_neg h, dif_neg h']

/-- hGL at the concrete carriers forces every admissible correction to be `x_0`-periodic on `halfSpace`. -/
theorem gl257_forces_periodic (Lm : MState →ₗ[ℝ] MSource) (Gm : MSource →ₗ[ℝ] MState)
    (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ)
    (hGL : KWFinal233.GLAt lam Ω N (KWMW248.Gt (D257 Lm Gm)) (KWMW248.R1t (D257 Lm Gm)))
    (n : ℕ) (hn : n < N) (w : Correction) (hw : OrdinaryDomainData (Ω n) lam w)
    (p : Point) (hp : p ∈ halfSpace) :
    correctionValue w (sh p) = correctionValue w p := by
  have hp' : sh p ∈ halfSpace := by
    show (0 : ℝ) < (sh p) 3
    rw [shift3]; exact hp
  have e1 := hGL n hn w hw hp
  have e2 := hGL n hn w hw hp'
  simp only at e1 e2
  have g : ∀ f, KWMW248.Gt (D257 Lm Gm) f (sh p) =
      KWMW248.Gt (D257 Lm Gm) f p := fun f => T257_periodic _ p
  have r : ∀ u, KWMW248.R1t (D257 Lm Gm) u (sh p) =
      KWMW248.R1t (D257 Lm Gm) u p := fun u => T257_periodic _ p
  rw [g, r] at e2
  exact sub_left_inj.mp (e2.symm.trans e1)

end KWMW257Review
