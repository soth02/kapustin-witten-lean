import KerRealAbstractCliffordDerivative1178

/-!
# J10 seam (a) unit SA4 (1190): translation-dilation identity for `principalA`

For `F_r(p) = F (c + r • p)`, `principalA α F_r q = r • principalA α F (c + r • q)`, for every real `r`
(including `r = 0`) and every `F`, with no differentiability hypothesis: `coordDeriv` is the totalized
Mathlib `deriv` along a coordinate line, and both sides vanish together where `deriv` is junk.

Port source: accepted Written 1172 PROOF (kerreal-j10fibre-1172-03076c); target text: accepted contract
`KerRealSeamAPort1186.SA4_stmt` (src/KerRealSeamAPortContract1186.lean:117-122). This module does NOT
import the contract; the check unit matches the statement.

The pinned Mathlib (c44e0c8) has no `deriv_comp_mul_left`, so the dilation chain rule
`deriv_comp_const_mul_rescale1190` is proved here by cases (`a = 0` / differentiable / not).
-/

set_option autoImplicit false

namespace KerRealSeamARescale1190

/-- Unconditional chain rule for a dilation of the real line (totalized `deriv`). -/
theorem deriv_comp_const_mul_rescale1190 (G : ℝ → ℝ) (a x : ℝ) :
    deriv (fun s => G (a * s)) x = a * deriv G (a * x) := by
  by_cases ha : a = 0
  · subst ha
    simp
  · by_cases hG : DifferentiableAt ℝ G (a * x)
    · have h1 : HasDerivAt (fun s : ℝ => a * s) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      have h2 : HasDerivAt (fun s => G (a * s)) (deriv G (a * x) * a) x :=
        hG.hasDerivAt.comp x h1
      rw [h2.deriv, mul_comm]
    · have hnot : ¬ DifferentiableAt ℝ (fun s => G (a * s)) x := by
        intro hd
        apply hG
        have h3 : DifferentiableAt ℝ (fun t : ℝ => a⁻¹ * t) (a * x) :=
          (differentiableAt_const a⁻¹).mul differentiableAt_id
        have hd' : DifferentiableAt ℝ (fun s => G (a * s)) ((fun t : ℝ => a⁻¹ * t) (a * x)) := by
          show DifferentiableAt ℝ (fun s => G (a * s)) (a⁻¹ * (a * x))
          rw [inv_mul_cancel_left₀ ha]
          exact hd
        have h4 : DifferentiableAt ℝ ((fun s => G (a * s)) ∘ (fun t : ℝ => a⁻¹ * t)) (a * x) :=
          hd'.comp (a * x) h3
        have h5 : ((fun s => G (a * s)) ∘ (fun t : ℝ => a⁻¹ * t)) = G := by
          funext t
          simp only [Function.comp_apply, mul_inv_cancel_left₀ ha]
        rwa [h5] at h4
      rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hG, mul_zero]

/-- `c + r • update q j s = update (c + r • q) j (c j + r * s)`. -/
theorem affine_update_rescale1190 (c q : KerRealE1SymbolBridge924.Z) (r : ℝ) (j : Fin 3) (s : ℝ) :
    c + r • Function.update q j s = Function.update (c + r • q) j (c j + r * s) := by
  funext i
  by_cases h : i = j
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- The coordinate derivative under `p ↦ c + r • p` (no differentiability hypothesis). -/
theorem coordDeriv_rescale1190 (b : KerRealE1SymbolBridge924.Z → ℝ) (c q : KerRealE1SymbolBridge924.Z)
    (r : ℝ) (j : Fin 3) :
    KerRealE1SymbolBridge924.coordDeriv (fun p => b (c + r • p)) q j =
      r * KerRealE1SymbolBridge924.coordDeriv b (c + r • q) j := by
  have hL : (fun s => b (c + r • Function.update q j s)) =
      fun s => b (Function.update (c + r • q) j (c j + r * s)) := by
    funext s
    rw [affine_update_rescale1190]
  have h1 : deriv (fun s => b (c + r • Function.update q j s)) (q j) =
      r * deriv (fun u => b (Function.update (c + r • q) j (c j + u))) (r * q j) := by
    rw [hL]
    exact deriv_comp_const_mul_rescale1190 (fun u => b (Function.update (c + r • q) j (c j + u))) r (q j)
  have h2 : deriv (fun u => b (Function.update (c + r • q) j (c j + u))) (r * q j) =
      deriv (fun t => b (Function.update (c + r • q) j t)) (c j + r * q j) :=
    deriv_comp_const_add (fun t => b (Function.update (c + r • q) j t)) (c j) (r * q j)
  have hpt : (c + r • q) j = c j + r * q j := by simp
  show deriv (fun s => b (c + r • Function.update q j s)) (q j) =
    r * deriv (fun s => b (Function.update (c + r • q) j s)) ((c + r • q) j)
  rw [h1, h2, hpt]

/-- `dvecN` under `p ↦ c + r • p`. -/
theorem dvecN_rescale1190 {n : ℕ} (F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (c q : KerRealE1SymbolBridge924.Z) (r : ℝ) (j : Fin 3) :
    KerRealAbstractCliffordDerivative1178.dvecN (fun p => F (c + r • p)) q j =
      r • KerRealAbstractCliffordDerivative1178.dvecN F (c + r • q) j := by
  unfold KerRealAbstractCliffordDerivative1178.dvecN
  rw [← WithLp.equiv_symm_smul]
  congr 1
  funext k
  exact coordDeriv_rescale1190 (fun z => F z k) c q r j

/-- **SA4.** The Whitney translation-dilation identity for `principalA`; type is the accepted contract
`KerRealSeamAPort1186.SA4_stmt` (src/KerRealSeamAPortContract1186.lean:117-122) verbatim. -/
theorem seamA_SA4_rescale1190 :
    ∀ {n m : ℕ} (α : Fin 3 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)))
      (F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n)) (c : KerRealE1SymbolBridge924.Z) (r : ℝ)
      (q : KerRealE1SymbolBridge924.Z),
      KerRealAbstractCliffordDerivative1178.principalA α (fun p => F (c + r • p)) q =
        r • KerRealAbstractCliffordDerivative1178.principalA α F (c + r • q) := by
  intro n m α F c r q
  unfold KerRealAbstractCliffordDerivative1178.principalA
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [dvecN_rescale1190, map_smul]

end KerRealSeamARescale1190
