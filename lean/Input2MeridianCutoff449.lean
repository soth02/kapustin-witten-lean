import Input2SeparatedTest433

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946
open scoped ContDiff

namespace Input2MeridianCutoff449

theorem meridian_cutoff_fderiv (ξ τ : ℝ → ℝ) {δ : ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hξs : tsupport ξ ⊆ Set.Ioo 0 1)
    (hδ : 0 < δ) (hδξ : ∀ b ∈ tsupport ξ, δ ≤ 1 - b ^ 2)
    (hτ : ContDiff ℝ ∞ τ) (hτ0 : ∀ s : ℝ, s ≤ δ / 2 → τ s = 0)
    (hτ1 : ∀ s : ℝ, δ ≤ s → τ s = 1)
    (x : Euc3) (hx1 : x 1 = 0) (hx : x 0 ^ 2 + x 2 ^ 2 = 1) :
    τ (x 0 ^ 2 + x 1 ^ 2) * ξ (x 2) = ξ (x 2) ∧
    fderiv ℝ (fun y : Euc3 => τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) x
      ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (0 : Fin 3) (1 : ℝ))) = 0 ∧
    fderiv ℝ (fun y : Euc3 => τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) x
      ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (1 : Fin 3) (1 : ℝ))) = 0 ∧
    fderiv ℝ (fun y : Euc3 => τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) x
      ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (2 : Fin 3) (1 : ℝ))) = deriv ξ (x 2) := by
  have dxi := hξ.differentiable (by simp)
  have dtau := hτ.differentiable (by simp)
  have hc (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt (x := x)
  have hp := ((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))
  have ht := (dtau _).hasDerivAt.comp_hasFDerivAt x hp
  have hi := (dxi _).hasDerivAt.comp_hasFDerivAt x (hc 2)
  have hd := ht.mul hi
  have formula (v : Euc3) :
      fderiv ℝ (fun y : Euc3 => τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) x v =
      τ (x 0 ^ 2 + x 1 ^ 2) * (deriv ξ (x 2) * v 2) +
      ξ (x 2) * (deriv τ (x 0 ^ 2 + x 1 ^ 2) *
        (x 0 * v 0 + x 0 * v 0 + (x 1 * v 1 + x 1 * v 1))) := by
    simpa [pow_two, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, mul_add] using congrArg (fun L : Euc3 →L[ℝ] ℝ => L v) hd.fderiv
  by_cases hb : x 2 ∈ tsupport ξ
  · have hs : δ ≤ x 0 ^ 2 + x 1 ^ 2 := by
      have := hδξ _ hb
      rw [hx1]
      nlinarith
    have htval := hτ1 _ hs
    have htwithin : HasDerivWithinAt τ 0 (Set.Ici δ) (x 0 ^ 2 + x 1 ^ 2) :=
      (hasDerivWithinAt_const _ _ (1 : ℝ)).congr_of_mem (fun s hs => hτ1 s hs) hs
    have htzero : deriv τ (x 0 ^ 2 + x 1 ^ 2) = 0 := by
      have hu := uniqueDiffOn_Ici δ _ hs
      rw [← ((dtau _).hasDerivAt.hasDerivWithinAt).derivWithin hu,
        htwithin.derivWithin hu]
    refine ⟨by rw [htval, one_mul], ?_, ?_, ?_⟩ <;>
      rw [formula] <;> simp [htval, htzero, Pi.single_apply]
  · have he : ξ =ᶠ[nhds (x 2)] (fun _ => (0 : ℝ)) :=
      not_mem_tsupport_iff_eventuallyEq.mp hb
    have hv : ξ (x 2) = 0 := he.eq_of_nhds
    have hdv : deriv ξ (x 2) = 0 := by
      rw [he.deriv_eq]
      simp
    refine ⟨by simp [hv], ?_, ?_, ?_⟩ <;>
      rw [formula] <;> simp [hv, hdv]


end Input2MeridianCutoff449
