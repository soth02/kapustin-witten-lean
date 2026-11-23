import Input3TangentialDerivative
import Input3KernelEntryContinuity
import Input3SliceDerivative

set_option autoImplicit false
open Filter Set Input3SeparatedKernel GmOffDiagSym159 GmOffDiagOverlap159
open scoped Topology

namespace Input3GuardedTangential

/-- The three original weighted multiplier rows give the classical tangential
derivatives of the value kernel on the entire interior off-diagonal domain. -/
theorem guarded (j : Fin 3) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (r : Tangent) (k l : Fin 24) (t : ℝ)
    (hguard : (∃ a : Fin 3, ¬ ∃ m : ℤ, (r + Pi.single j t : Tangent) a = 6 * (m : ℝ)) ∨ y ≠ s) :
    HasDerivAt (fun u : ℝ => kernel 0 y s (r + Pi.single j u) k l)
      ((y⁻¹ : ℝ) • kernel j.succ.castSucc y s (r + Pi.single j t) k l) t := by
  by_cases hys : y = s
  · subst s
    obtain ⟨a, ha⟩ := hguard.resolve_right (not_not_intro rfl)
    let T : ℝ → Tangent := fun u => r + Pi.single j u
    have hT : Continuous T := continuous_const.add (continuous_single (π := fun _ : Fin 3 => ℝ) j)
    have hphase : dj a (T t) ≠ 0 := fun h => ha ((GmFourierContinuity249.dj_eq_zero_iff249 a _).mp h)
    let ψ : ℝ × ℝ → Input3KernelEntryContinuity.Param := fun p => ((y,p.1),T p.2)
    have hψ : Continuous ψ := (continuous_const.prodMk continuous_fst).prodMk (hT.comp continuous_snd)
    have he (i : Fin 5) (u : ℝ) (hp : dj a (T u) ≠ 0) :
        ContinuousAt (fun z : ℝ × ℝ => kernel i y z.1 (T z.2) k l) (y,u) :=
      (Input3KernelEntryContinuity.at_nonlattice i hy hy4 hy hy4 (T u) a hp k l).comp (f := ψ) (x := (y,u)) hψ.continuousAt
    apply Input3SliceDerivative.at_slice
      (F := fun s u => kernel 0 y s (T u) k l)
      (D := fun s u => (y⁻¹ : ℝ) • kernel j.succ.castSucc y s (T u) k l)
    · filter_upwards [((GmFourierContinuity249.continuous_dj249 a).comp hT).continuousAt.eventually_ne hphase] with u hu
      exact he 0 u hu
    · exact continuousAt_const.smul (he j.succ.castSucc t hphase)
    · have hband : ∀ᶠ z : ℝ × ℝ in (𝓝[>] y) ×ˢ 𝓝 t, z.1 ∈ Ioo y 4 :=
        tendsto_fst (Ioo_mem_nhdsGT hy4)
      filter_upwards [hband] with z hz
      exact Input3TangentialDerivative.separated j hy hy4 (hy.trans hz.1) hz.2 hz.1.ne r k l z.2
  · exact Input3TangentialDerivative.separated j hy hy4 hs hs4 hys r k l t

/-- Directional derivative at the displacement itself. -/
theorem at_zero (j : Fin 3) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (r : Tangent) (k l : Fin 24)
    (hguard : (∃ a : Fin 3, ¬ ∃ m : ℤ, r a = 6 * (m : ℝ)) ∨ y ≠ s) :
    HasDerivAt (fun u : ℝ => kernel 0 y s (r + Pi.single j u) k l)
      ((y⁻¹ : ℝ) • kernel j.succ.castSucc y s r k l) 0 := by
  simpa using guarded j hy hy4 hs hs4 r k l 0 (by simpa using hguard)

end Input3GuardedTangential
