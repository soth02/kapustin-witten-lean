import Input1StepANablaXi066
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
namespace Input1StepBOperator

/-- The three Lie weights, with no contribution represented by the empty option. -/
abbrev Weight := Option Ordering

namespace Weight
abbrev plus : Weight := some .gt
abbrev middle : Weight := some .eq
abbrev minus : Weight := some .lt
abbrev absent : Weight := none
end Weight

/-- The first two complex pairs use weight k; the third and fourth use weight k+1.
The fourth pair is (ct+i b3)/2. -/
noncomputable def rowWeight (s : Fin 4) (r : Fin 8) : Weight :=
  let first := r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 6
  if first then ![Weight.plus, Weight.middle, Weight.minus, Weight.absent] s
  else ![Weight.absent, Weight.plus, Weight.middle, Weight.minus] s

noncomputable def partner : Fin 8 → Fin 8 := ![1,0,7,6,5,4,3,2]
def phase : Fin 8 → ℝ := ![-1,1,1,1,1,-1,-1,-1]

/-- Real and imaginary coefficient rows are paired before projection to σ₁ ∓ iσ₂. -/
noncomputable def horizontal (t : ℝ) (r : Fin 8) (j : Fin 3) : V →L[ℝ] ℝ :=
  let e := fun a b => (EuclideanSpace.proj (𝕜 := ℝ) (a,b) : V →L[ℝ] ℝ)
  ![(2:ℝ)⁻¹ • (e r 0 + (t * phase r) • e (partner r) 1),
    (2:ℝ)⁻¹ • (e r 1 - (t * phase r) • e (partner r) 0), 0] j

noncomputable def cell (s : Fin 4) (r : Fin 8) (j : Fin 3) : V →L[ℝ] ℝ :=
  match rowWeight s r with
  | some .gt => horizontal 1 r j
  | some .lt => horizontal (-1) r j
  | some .eq => if j = 2 then EuclideanSpace.proj (𝕜 := ℝ) (r,j) else 0
  | none => 0

noncomputable def project (s : Fin 4) : V →L[ℝ] V :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 8 × Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun ij => cell s ij.1 ij.2))

theorem project_apply (s : Fin 4) (v : V) (r : Fin 8) (j : Fin 3) :
    project s v (r,j) = cell s r j v := rfl

end Input1StepBOperator
