import ConjB410
import Nonvac272
/-! Job 414: the review-406 R-W2 witness `V = (y^2 (e0,e1,e2,0), 0)` as a correction, with its exact
coordinate derivatives (the inputs of the eight per-row lemmas). -/
noncomputable section
open Set Filter
open scoped Topology

namespace KWConjB414
open KWTargetPerturbation KWStaticKWAlgebra KWStaticKWReconstruction KWA4NahmTau
open KWStaticKWDerivatives (coordDeriv slice)

/-- Height profile `G y = (y^2 • standardTriad, 0)`. -/
noncomputable def G (y : ℝ) : KWA1BackgroundInteraction.State := (y ^ 2 • standardTriad, 0)

/-- Its derivative `G' y = (2y • standardTriad, 0)`. -/
noncomputable def G' (y : ℝ) : KWA1BackgroundInteraction.State := ((2 * y) • standardTriad, 0)

/-- The R-W2 witness as a correction. -/
noncomputable def V : Correction := KWL0321.corrOf (fun q => G (q 3))

theorem V1 : V.1 = fun q i => (q 3) ^ 2 • standardTriad i := rfl
theorem V2 : V.2 = fun _ => 0 := rfl

theorem cd_V1 (p : Point) (axis i : Fin 4) (k : Fin 3) :
    coordDeriv (fun q => V.1 q i k) p axis = if axis = 3 then 2 * p 3 * standardTriad i k else 0 := by
  unfold coordDeriv slice
  by_cases h : axis = 3
  · subst h
    have e : (fun s : ℝ => V.1 (Function.update p 3 s) i k) = fun s => s ^ 2 * standardTriad i k := by
      funext s; simp [V1]
    rw [e, if_pos rfl]
    have := ((hasDerivAt_pow 2 (p 3)).mul_const (standardTriad i k)).deriv
    rw [this]; ring
  · have e : (fun s : ℝ => V.1 (Function.update p axis s) i k) = fun _ => (p 3) ^ 2 * standardTriad i k := by
      funext s; simp [V1, Function.update_apply, Ne.symm h]
    rw [e, if_neg h, deriv_const]

theorem cd_V2 (p : Point) (axis i : Fin 4) (k : Fin 3) :
    coordDeriv (fun q => V.2 q i k) p axis = 0 := by
  unfold coordDeriv slice; simp [V2]

theorem der_V1 (p : Point) :
    derivatives V.1 p = fun axis i k => if axis = 3 then 2 * p 3 * standardTriad i k else 0 := by
  funext axis i k; exact cd_V1 p axis i k

theorem der_V2 (p : Point) : derivatives V.2 p = fun _ _ _ => 0 := by
  funext axis i k; exact cd_V2 p axis i k

theorem G_hasDeriv (y : ℝ) : HasDerivAt G (G' y) y := by
  have h1 := (hasDerivAt_pow 2 y).smul_const standardTriad
  have h2 := h1.prodMk (hasDerivAt_const y (0 : KWStaticKWAlgebra.Fields))
  convert h2 using 1
  simp [G']

theorem G_cont : Continuous G := by
  unfold G; exact ((continuous_pow 2).smul continuous_const).prodMk continuous_const

theorem G'_cont : Continuous G' := by
  unfold G'; exact ((continuous_const.mul continuous_id).smul continuous_const).prodMk continuous_const

theorem GV_diff (p : Point) : DifferentiableAt ℝ (fun q : Point => G (q 3)) p :=
  DifferentiableAt.comp (g := G) (f := fun q : Point => q 3) p (G_hasDeriv (p 3)).differentiableAt
    (differentiableAt_apply 3 p)

end KWConjB414
