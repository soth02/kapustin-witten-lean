import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# STATIC-H0-FIB-Lean (job static-h0-fib-lean-205)

Abstract FIB step of dag-hg (written: review 200), pure Mathlib, complex Hilbert space `E`,
`T H : E →ₗ.[ℂ] E` (`LinearPMap`), `T ≤ H`, `IsSelfAdjoint H` (Mathlib: `H† = H`).

* `fib_selfAdjoint_isFormalAdjoint`: a self-adjoint `H` is its own formal adjoint.
* `fib_le_adjoint`: `T ≤ H`, `Dense T.domain`, `IsSelfAdjoint H` give `H ≤ T†`.
* `fib_routeB` (200 S3 / F1, Route B): add `H.domain = T†.domain`; then `T† = H`.
* `fib_im_inner_eq_zero`: `Im ⟪H g, g⟫ = 0` for `g ∈ dom H`.
* `fib_step`: `T† x = (I ξ) x`, `ξ ≠ 0` real, gives `x = 0`.

The concrete operators (`T = H0(d)|C3`, `H = T̄`) and the written inputs (183:28 `D(H) = D(T*)`,
197 FOU) enter only as the hypotheses `hTH`, `hT`, `hSA`, `hdom`, `hx`.
-/

namespace KWFib205

open scoped LinearPMap ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem fib_selfAdjoint_isFormalAdjoint {H : E →ₗ.[ℂ] E} (hSA : IsSelfAdjoint H) :
    H.IsFormalAdjoint H := by
  have h := LinearPMap.adjoint_isFormalAdjoint (IsSelfAdjoint.dense_domain hSA)
  rw [LinearPMap.isSelfAdjoint_def.mp hSA] at h
  exact h

theorem fib_le_adjoint {T H : E →ₗ.[ℂ] E} (hTH : T ≤ H) (hT : Dense (T.domain : Set E))
    (hSA : IsSelfAdjoint H) : H ≤ T† := by
  have hHH := fib_selfAdjoint_isFormalAdjoint hSA
  have hTHf : T.IsFormalAdjoint H := by
    intro x y
    obtain ⟨z, hxz, hTz⟩ := LinearPMap.exists_of_le hTH x
    rw [hTz, hxz]
    exact hHH z y
  exact LinearPMap.IsFormalAdjoint.le_adjoint hT hTHf

theorem fib_routeB {T H : E →ₗ.[ℂ] E} (hTH : T ≤ H) (hT : Dense (T.domain : Set E))
    (hSA : IsSelfAdjoint H) (hdom : H.domain = T†.domain) : T† = H :=
  (LinearPMap.eq_of_le_of_domain_eq (fib_le_adjoint hTH hT hSA) hdom).symm

theorem fib_im_inner_eq_zero {H : E →ₗ.[ℂ] E} (hSA : IsSelfAdjoint H) (g : H.domain) :
    (⟪H g, (g : E)⟫_ℂ).im = 0 := by
  have h1 : ⟪H g, (g : E)⟫_ℂ = ⟪(g : E), H g⟫_ℂ := fib_selfAdjoint_isFormalAdjoint hSA g g
  have h2 : conj ⟪H g, (g : E)⟫_ℂ = ⟪H g, (g : E)⟫_ℂ := by
    rw [inner_conj_symm, ← h1]
  exact Complex.conj_eq_iff_im.mp h2

theorem fib_step {T H : E →ₗ.[ℂ] E} (hTH : T ≤ H) (hT : Dense (T.domain : Set E))
    (hSA : IsSelfAdjoint H) (hdom : H.domain = T†.domain)
    (ξ : ℝ) (hξ : ξ ≠ 0) (x : T†.domain)
    (hx : T† x = (Complex.I * (ξ : ℂ)) • (x : E)) : (x : E) = 0 := by
  have hxH : (x : E) ∈ H.domain := by rw [hdom]; exact x.2
  have hHg : H ⟨x, hxH⟩ = (Complex.I * (ξ : ℂ)) • (x : E) := by
    rw [← hx]
    exact (fib_le_adjoint hTH hT hSA).2 rfl
  have him := fib_im_inner_eq_zero hSA ⟨x, hxH⟩
  rw [hHg] at him
  simp only [inner_smul_left, inner_self_eq_norm_sq_to_K] at him
  have key : ξ * ‖(x : E)‖ ^ 2 = 0 := by
    have h3 : (starRingEnd ℂ (Complex.I * (ξ : ℂ)) * ((‖(x : E)‖ : ℂ) ^ 2)).im
        = -(ξ * ‖(x : E)‖ ^ 2) := by
      rw [← Complex.ofReal_pow, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      simp
    have h4 : ((starRingEnd ℂ) (Complex.I * (ξ : ℂ)) * ((‖(x : E)‖ : ℂ) ^ 2)).im = 0 := him
    rw [h3] at h4
    linarith
  have hn : ‖(x : E)‖ ^ 2 = 0 := (mul_eq_zero.mp key).resolve_left hξ
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hn)

end KWFib205
