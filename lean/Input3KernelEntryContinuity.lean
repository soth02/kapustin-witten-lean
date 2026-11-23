import Input3LiteralHR
import Input3SeparatedKernel

set_option autoImplicit false
open Set Filter Input3SeparatedKernel GmOffDiagSym159 GmOffDiagOverlap159
open scoped Topology

namespace Input3KernelEntryContinuity

abbrev Param := (ℝ × ℝ) × Tangent

/-- Complex entries of the five original kernels are continuous near
an interior pair with a nonlattice tangential displacement. -/
theorem at_nonlattice (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (r : Tangent) (a : Fin 3) (ha : dj a r ≠ 0)
    (k l : Fin 24) :
    ContinuousAt (fun p : Param => kernel i p.1.1 p.1.2 p.2 k l) ((y,s),r) := by
  let U : Set Param := {p | ((∃ j : Fin 3, ¬ ∃ m : ℤ, p.2 j = 6 * (m : ℝ)) ∨
    p.1.1 ≠ p.1.2) ∧ 0 < p.1.1 ∧ p.1.1 < 4 ∧ 0 < p.1.2 ∧ p.1.2 < 4}
  have hrow : ContinuousOn (fun p : Param => (kernel i p.1.1 p.1.2 p.2).map Complex.re) U :=
    Input3LiteralHR.literal_hr_cont i
  have hy' : ∀ᶠ p : Param in 𝓝 ((y,s),r), p.1.1 ∈ Ioo (0 : ℝ) 4 :=
    (continuous_fst.comp continuous_fst).continuousAt (Ioo_mem_nhds hy hy4)
  have hs' : ∀ᶠ p : Param in 𝓝 ((y,s),r), p.1.2 ∈ Ioo (0 : ℝ) 4 :=
    (continuous_snd.comp continuous_fst).continuousAt (Ioo_mem_nhds hs hs4)
  have hphase : ∀ᶠ p : Param in 𝓝 ((y,s),r), dj a p.2 ≠ 0 :=
    ((GmFourierContinuity249.continuous_dj249 a).comp continuous_snd).continuousAt.eventually_ne ha
  have hmem : U ∈ 𝓝 ((y,s),r) := by
    filter_upwards [hy', hs', hphase] with p hY hS hp
    exact ⟨Or.inl ⟨a,fun hm => hp ((GmFourierContinuity249.dj_eq_zero_iff249 a _).mpr hm)⟩,
      hY.1,hY.2,hS.1,hS.2⟩
  have hev : Continuous (fun M : Matrix (Fin 24) (Fin 24) ℝ => M k l) :=
    (continuous_apply l).comp (continuous_apply k)
  have he : ContinuousAt (fun p : Param => ((kernel i p.1.1 p.1.2 p.2 k l).re : ℂ)) ((y,s),r) :=
    Complex.continuous_ofReal.continuousAt.comp (hev.continuousAt.comp (hrow.continuousAt hmem))
  simpa only [ofReal_real_kernel] using he

end Input3KernelEntryContinuity
