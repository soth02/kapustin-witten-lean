import Regular484
set_option autoImplicit false
open scoped Topology
open KWCoordinateLaplacian KWEnergyStepC3AK083N361
namespace KWKnotFrame484
 theorem second_of_jets {f g : ℝ → ℝ} {x v : ℝ}
    (h : ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t) (hg : HasDerivAt g v x) :
    deriv (deriv f) x = v := by
  exact (hg.congr_of_eventuallyEq (h.mono (fun t ht => ht.deriv))).deriv
 theorem logQuad_first (c b t : ℝ) (hs : (t-c)^2+b ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ((t-c)^2+b))
      (2*(t-c)/((t-c)^2+b)) t := by
  convert ((((hasDerivAt_id t).sub_const c).pow 2).add_const b).log hs using 1 <;> simp only [id_eq] <;> ring
 theorem logQuad_second (c b x : ℝ) (hs : 0 < (x-c)^2+b) :
    deriv (deriv (fun t : ℝ => Real.log ((t-c)^2+b))) x =
      2/((x-c)^2+b) - 4*(x-c)^2/((x-c)^2+b)^2 := by
  apply second_of_jets (g := fun t => 2*(t-c)/((t-c)^2+b))
  · have hn : ∀ᶠ t in 𝓝 x, 0 < (t-c)^2+b :=
      (show Continuous (fun t : ℝ => (t-c)^2+b) by fun_prop).continuousAt.eventually (lt_mem_nhds hs)
    exact hn.mono (fun t ht => logQuad_first c b t ht.ne')
  · convert (((hasDerivAt_id x).sub_const c).const_mul 2).div
      ((((hasDerivAt_id x).sub_const c).pow 2).add_const b) hs.ne' using 1 <;>
      field_simp <;> ring
 theorem log_second (x : ℝ) (hx : x ≠ 0) :
    deriv (deriv Real.log) x = -(1/x^2) := by
  apply second_of_jets (g := fun t => t⁻¹)
  · exact (eventually_ne_nhds hx).mono (fun t ht => Real.hasDerivAt_log ht)
  · simpa [one_div] using (hasDerivAt_inv hx)
 theorem model_split (a c : ℝ) (ha : 0 < a) (p : Point) (hp : 0 < p.2.2) :
    Real.log (2*a*p.2.2*Rp c p) = Real.log (2*a) + Real.log p.2.2 +
      (1/2:ℝ)*Real.log ((p.1-c)^2+p.2.1^2+p.2.2^2) := by
  have hs : 0 < (p.1-c)^2+p.2.1^2+p.2.2^2 := by positivity
  rw [KWEnergyStepC3PT392Bridge416.Rp_eq]
  unfold KWEnergyStepC3PT392Bridge416.Sq
  rw [Real.log_mul (mul_pos (by positivity) hp).ne' (Real.sqrt_pos.mpr hs).ne',
    Real.log_mul (by positivity : 2*a ≠ 0) hp.ne', Real.log_sqrt hs.le]
  ring
theorem profile_first (B c b t : ℝ) (hs : (t-c)^2+b ≠ 0) :
    HasDerivAt (fun t : ℝ => B + (1/2:ℝ)*Real.log ((t-c)^2+b))
      ((t-c)/((t-c)^2+b)) t := by
  convert ((logQuad_first c b t hs).const_mul (1/2)).const_add B using 1 <;> ring
 theorem profile_second (B c b x : ℝ) (hs : 0 < (x-c)^2+b) :
    deriv (deriv (fun t : ℝ => B + (1/2:ℝ)*Real.log ((t-c)^2+b))) x =
      1/((x-c)^2+b) - 2*(x-c)^2/((x-c)^2+b)^2 := by
  apply second_of_jets (g := fun t => (t-c)/((t-c)^2+b))
  · have hn : ∀ᶠ t in 𝓝 x, 0 < (t-c)^2+b :=
      (show Continuous (fun t : ℝ => (t-c)^2+b) by fun_prop).continuousAt.eventually (lt_mem_nhds hs)
    exact hn.mono (fun t ht => profile_first B c b t ht.ne')
  · convert ((hasDerivAt_id x).sub_const c).div
      ((((hasDerivAt_id x).sub_const c).pow 2).add_const b) hs.ne' using 1 <;>
      simp only [id_eq] <;> field_simp <;> ring
 theorem vertical_first (B b t : ℝ) (ht : t ≠ 0) (hs : t^2+b ≠ 0) :
    HasDerivAt (fun t : ℝ => B + Real.log t + (1/2:ℝ)*Real.log (t^2+b))
      (t⁻¹+t/(t^2+b)) t := by
  have hp := profile_first 0 0 b t (by simpa using hs)
  have hh := ((Real.hasDerivAt_log ht).const_add B).add hp
  simpa using hh
 theorem vertical_second (B b x : ℝ) (hx : 0 < x) (hs : 0 < x^2+b) :
    deriv (deriv (fun t : ℝ => B + Real.log t + (1/2:ℝ)*Real.log (t^2+b))) x =
      -(1/x^2) + 1/(x^2+b) - 2*x^2/(x^2+b)^2 := by
  apply second_of_jets (g := fun t => t⁻¹+t/(t^2+b))
  · have hn : ∀ᶠ t in 𝓝 x, 0 < t^2+b :=
      (show Continuous (fun t : ℝ => t^2+b) by fun_prop).continuousAt.eventually (lt_mem_nhds hs)
    filter_upwards [hn, (eventually_ne_nhds hx.ne')] with t ht htn
    exact vertical_first B b t htn ht.ne'
  · convert (hasDerivAt_inv hx.ne').add
      ((hasDerivAt_id x).div (((hasDerivAt_id x).pow 2).add_const b) hs.ne') using 1 <;>
      simp only [id_eq] <;> field_simp <;> ring
end KWKnotFrame484
