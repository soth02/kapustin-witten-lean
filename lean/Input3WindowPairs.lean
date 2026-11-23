import Input3WindowLocalTransfer
open MeasureTheory Set Filter CubeOrthogonality1160 Input3AllPeriodSeparation
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3ContinuousWindow

theorem value_bound (f : Space→ℂ) (hf : Continuous f) (hp : ∀ x j, f (x+Pi.single j 6)=f x)
    (x : Space) {C : ℝ} (hB : ∃ O∈𝓝 (0:Space), ∀ᶠ t in atTop, ∀ r∈O, ‖smoothReadout t f (r+x)‖≤C) :
    ‖f x‖≤C := by
  have h := local_bound (F:=fun t r => smoothReadout t f (r+x)) (f:=fun r => f (r+x))
    (fun t => (smooth_cont t f).comp (continuous_id.add continuous_const))
    (hf.comp (continuous_id.add continuous_const)) (shifted_error f hf hp x) hB
  simpa using h

/-- Both points may lie on seams or on different height slices. The same small
horizontal displacement is applied to both physical points. -/
theorem pair_bound (f g : Space→ℂ) (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x j, f (x+Pi.single j 6)=f x) (hq : ∀ x j, g (x+Pi.single j 6)=g x)
    (x y : Space) {C : ℝ} (hB : ∃ O∈𝓝 (0:Space), ∀ᶠ t in atTop, ∀ r∈O,
      ‖smoothReadout t f (r+x)-smoothReadout t g (r+y)‖≤C) :
    ‖f x-g y‖≤C := by
  let F := fun t (r : Space) => smoothReadout t f (r+x)-smoothReadout t g (r+y)
  let G := fun r : Space => f (r+x)-g (r+y)
  have hF (t : ℕ) : Continuous (F t) := ((smooth_cont t f).comp (continuous_id.add continuous_const)).sub
    ((smooth_cont t g).comp (continuous_id.add continuous_const))
  have hG : Continuous G := (hf.comp (continuous_id.add continuous_const)).sub (hg.comp (continuous_id.add continuous_const))
  let E := fun t r => smoothReadout t f (r+x)-f (r+x)
  let D := fun t r => smoothReadout t g (r+y)-g (r+y)
  have hE (t : ℕ) : Continuous (E t) := ((smooth_cont t f).sub hf).comp (continuous_id.add continuous_const)
  have hD (t : ℕ) : Continuous (D t) := ((smooth_cont t g).sub hg).comp (continuous_id.add continuous_const)
  have hu (t : ℕ) : (∫ r in Q 3, ‖F t r-G r‖^2) ≤
      2*((∫ r in Q 3, ‖E t r‖^2)+(∫ r in Q 3, ‖D t r‖^2)) := by
    have hI := integrableOn_Q_of_continuous 3 ((hE t).norm.pow 2)
    have hJ := integrableOn_Q_of_continuous 3 ((hD t).norm.pow 2)
    rw [←integral_add hI hJ,←integral_const_mul]
    apply integral_mono (integrableOn_Q_of_continuous 3 (((hF t).sub hG).norm.pow 2)) ((hI.add hJ).const_mul 2)
    intro r
    have e : F t r-G r=E t r-D t r := by dsimp [F,G,E,D];abel
    change ‖F t r-G r‖^2≤2*(‖E t r‖^2+‖D t r‖^2)
    rw [e]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    nlinarith only [sq_nonneg (‖E t r‖-‖D t r‖)]
  have hl := ((shifted_error f hf hp x).add (shifted_error g hg hq y)).const_mul 2
  have H := local_bound hF hG (squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) hu (by simpa only [add_zero,mul_zero,E,D] using hl)) hB
  simpa only [G,zero_add] using H

end Input3ContinuousWindow
