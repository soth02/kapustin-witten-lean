import Defs454
set_option autoImplicit false
noncomputable section
namespace KWAssembly474
open KWCoordinateLaplacian KWNamed454
open scoped Topology

/-! Owned re-proofs of review 465's certified rows RC-1 (row (c)) and RC-2 (guarded scalar log).
Written fresh in this module; nothing is imported from the review folder. -/

theorem second_affine474 (f : ℝ → ℝ) (a r t : ℝ)
    (hf : SliceRegular1 f (a+r*t)) :
    deriv (deriv (fun s => f (a+r*s))) t = r^2 * deriv (deriv f) (a+r*t) := by
  have hin : ∀ s : ℝ, HasDerivAt (fun s : ℝ => a+r*s) r s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul r).const_add a
  have hc : Continuous (fun s : ℝ => a+r*s) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have he : deriv (fun s => f (a+r*s)) =ᶠ[𝓝 t] (fun s => deriv f (a+r*s)*r) := by
    filter_upwards [hc.continuousAt.tendsto.eventually hf.1] with s hs
    exact (hs.hasDerivAt.comp s (hin s)).deriv
  have hd := (hf.2.hasDerivAt.comp t (hin t)).mul_const r
  have hh := (hd.congr_of_eventuallyEq he).deriv
  calc
    deriv (deriv (fun s => f (a+r*s))) t = (deriv (deriv f) (a+r*t)*r)*r := hh
    _ = r^2 * deriv (deriv f) (a+r*t) := by ring

-- Row (c): the coordinate Laplacian of the affine rescale.
theorem laplacian_rescale474 (f : Point → ℝ) (q : Point) (r : ℝ) (z : Point)
    (hf : SliceRegular f (q.1+r*z.1,q.2.1+r*z.2.1,q.2.2+r*z.2.2)) :
    laplacian (rescale f q r) z =
      r^2 * laplacian f (q.1+r*z.1,q.2.1+r*z.2.1,q.2.2+r*z.2.2) := by
  have hx : deriv (deriv (xSlice (rescale f q r) z)) z.1 =
      r^2 * deriv (deriv (xSlice f (q.1+r*z.1,q.2.1+r*z.2.1,q.2.2+r*z.2.2)))
        (q.1+r*z.1,q.2.1+r*z.2.1,q.2.2+r*z.2.2).1 :=
    second_affine474 (xSlice f (q.1+r*z.1,q.2.1+r*z.2.1,q.2.2+r*z.2.2)) q.1 r z.1 hf.1
  have hw : deriv (deriv (wSlice (rescale f q r) z)) z.2.1 =
      r^2 * deriv (deriv (wSlice f (q.1+r*z.1,q.2.1+r*z.2.1,q.2.2+r*z.2.2)))
        (q.1+r*z.1,q.2.1+r*z.2.1,q.2.2+r*z.2.2).2.1 :=
    second_affine474 (wSlice f (q.1+r*z.1,q.2.1+r*z.2.1,q.2.2+r*z.2.2)) q.2.1 r z.2.1 hf.2.1
  have hy : deriv (deriv (ySlice (rescale f q r) z)) z.2.2 =
      r^2 * deriv (deriv (ySlice f (q.1+r*z.1,q.2.1+r*z.2.1,q.2.2+r*z.2.2)))
        (q.1+r*z.1,q.2.1+r*z.2.1,q.2.2+r*z.2.2).2.2 :=
    second_affine474 (ySlice f (q.1+r*z.1,q.2.1+r*z.2.1,q.2.2+r*z.2.2)) q.2.2 r z.2.2 hf.2.2
  unfold laplacian
  rw [hx, hw, hy]
  ring

-- RC-2: guarded scalar log transfer, |x-1| <= t <= 1/2 gives |log x| <= 2t.
theorem abs_log_of_close474 (x t : ℝ) (ht : 0 ≤ t) (htop : t ≤ 1/2)
    (hx : |x-1| ≤ t) : |Real.log x| ≤ 2*t := by
  have hb := abs_le.mp hx
  have hp : 0 < x := by linarith
  have hupper := Real.log_le_sub_one_of_pos hp
  have hlower := Real.one_sub_inv_le_log_of_pos hp
  have hinv : x⁻¹ ≤ 1+2*t := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- C1 (scalar level): the t <= 1/2 guard of abs_log_of_close474 is load-bearing.
theorem log_guard_needed474 :
    ¬ (∀ x t : ℝ, 0 < x → 0 ≤ t → |x-1| ≤ t → |Real.log x| ≤ 2*t) := by
  intro h
  have hp : 0 < Real.exp (-3) := Real.exp_pos _
  have he : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hh := h (Real.exp (-3)) 1 hp (by norm_num)
    (by rw [abs_of_nonpos (by linarith)]; linarith)
  rw [Real.log_exp] at hh
  norm_num at hh

end KWAssembly474
