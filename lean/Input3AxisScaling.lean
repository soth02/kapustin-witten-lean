import SegmentHelpers224
open Filter
open scoped Topology
set_option autoImplicit false
namespace Input3AxisScaling

theorem local_scale (f : ℝ → ℂ) (c : ℝ) (m : ℕ) (hm : m≤6) (b : ℝ)
    (hf : ContDiffAt ℝ 6 f (c*b)) :
    iteratedDeriv m (fun t => f (c*t)) b = c^m • iteratedDeriv m f (c*b) := by
  induction m generalizing b with
  | zero => simp
  | succ n ih =>
    have hlin : HasDerivAt (fun t : ℝ => c*t) c b := by simpa using (hasDerivAt_id b).const_mul c
    have hev : ∀ᶠ t in nhds b, ContDiffAt ℝ 6 f (c*t) :=
      hlin.continuousAt.tendsto.eventually (hf.eventually (by simp))
    have heq : iteratedDeriv n (fun t => f (c*t)) =ᶠ[nhds b] fun t => c^n • iteratedDeriv n f (c*t) :=
      hev.mono fun t ht => ih (by omega) t ht
    rw [iteratedDeriv_succ,heq.deriv_eq]
    have hd := (GmActualSegment224.tower_deriv f (c*b) hf n (by omega)).scomp b hlin
    have h := hd.const_smul (c^n)
    change deriv (fun t => c^n • iteratedDeriv n f (c*t)) b=_
    exact h.deriv.trans (by rw [pow_succ,smul_smul])

end Input3AxisScaling
