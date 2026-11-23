import KerRealConjCutoffDbar217

/-! KC-int height slice (planner unit kernel/228/KCI-gslice).

For `PairSmooth m` and `y > 0`, the slice `g ζ := m₀ − i m₁` at `(Re ζ, Im ζ, y)` is `C^∞` on `ℂ`,
`2 ∂̄g = (∂₀m₀ + ∂₁m₁) + i (∂₁m₀ − ∂₀m₁)` with `∂̄ = (D₁ + i D_I)/2`, and under the two horizontal
equations alone `weight · ‖∂̄g‖ ≤ ‖c‖` (in fact `= ‖c‖/2`).

The three exported theorems are stated exactly as in the frozen skeleton (STATEMENT.lean of card
KERNEL-P-KC-INT-HEIGHT-SLICE-FOR-PAIRSMOOTH-M-AND-Lean). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealKCIntHeightSlice226
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open scoped ContDiff

/-- The height-`y` slice map `ζ ↦ (Re ζ, Im ζ, y)` is smooth. -/
theorem slicePath_contDiff (y : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun ζ : ℂ => (![ζ.re, ζ.im, y] : SpatialPoint)) := by
  rw [contDiff_pi]
  intro i; fin_cases i
  · simp; exact Complex.reCLM.contDiff
  · simp; exact Complex.imCLM.contDiff
  · simp; exact contDiff_const

/-- `m` restricted to the height-`y` slice is smooth (the slice lies in the open half-space). -/
theorem slice_field_contDiff (m : SpatialPoint → PairValue) (hm : PairSmooth m)
    (y : ℝ) (hy : 0 < y) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun ζ : ℂ => m ![ζ.re, ζ.im, y]) := by
  rw [contDiff_iff_contDiffAt]
  intro ζ
  have hon : ContDiffOn ℝ (∞ : WithTop ℕ∞) m spatialH := hm
  have hat : ContDiffAt ℝ (∞ : WithTop ℕ∞) m ![ζ.re, ζ.im, y] :=
    hon.contDiffAt (KerRealConjCutoffDbar217.isOpen_spatialH'.mem_nhds
      (KerRealConjCutoffDbar217.mem_spatialH_triple ζ.re ζ.im y hy))
  exact hat.comp ζ (slicePath_contDiff y).contDiffAt

theorem slice_contDiff226 (m : SpatialPoint → PairValue) (hm : PairSmooth m)
    (y : ℝ) (hy : 0 < y) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun ζ : ℂ =>
      (m ![ζ.re, ζ.im, y] 0 : ℂ) - Complex.I * (m ![ζ.re, ζ.im, y] 1 : ℂ)) := by
  have hF := slice_field_contDiff m hm y hy
  have h0 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ζ : ℂ => m ![ζ.re, ζ.im, y] 0) :=
    contDiff_euclidean.1 hF 0
  have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ζ : ℂ => m ![ζ.re, ζ.im, y] 1) :=
    contDiff_euclidean.1 hF 1
  have c0 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ζ : ℂ => (m ![ζ.re, ζ.im, y] 0 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h0
  have c1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ζ : ℂ => (m ![ζ.re, ζ.im, y] 1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h1
  exact c0.sub (contDiff_const.mul c1)

/-- The `∂̄` formula at a point written as `x + i w`. -/
theorem slice_dbar_line (m : SpatialPoint → PairValue) (hm : PairSmooth m)
    (y : ℝ) (hy : 0 < y) (x w : ℝ) :
    (fderiv ℝ (fun ξ : ℂ => (m ![ξ.re, ξ.im, y] 0 : ℂ) - Complex.I * (m ![ξ.re, ξ.im, y] 1 : ℂ))
          ((x : ℂ) + Complex.I * (w : ℂ)) 1 +
        Complex.I * fderiv ℝ (fun ξ : ℂ =>
          (m ![ξ.re, ξ.im, y] 0 : ℂ) - Complex.I * (m ![ξ.re, ξ.im, y] 1 : ℂ))
          ((x : ℂ) + Complex.I * (w : ℂ)) Complex.I) / 2 =
      (((pairDerivative m 0 ![x, w, y] 0 + pairDerivative m 1 ![x, w, y] 1 : ℝ) : ℂ) +
        Complex.I * ((pairDerivative m 1 ![x, w, y] 0 -
          pairDerivative m 0 ![x, w, y] 1 : ℝ) : ℂ)) / 2 := by
  set G : ℂ → ℂ := fun ξ : ℂ =>
    (m ![ξ.re, ξ.im, y] 0 : ℂ) - Complex.I * (m ![ξ.re, ξ.im, y] 1 : ℂ) with hGdef
  have hd : DifferentiableAt ℝ G ((x : ℂ) + Complex.I * (w : ℂ)) :=
    (slice_contDiff226 m hm y hy).differentiable (by simp) _
  have hl0 : HasDerivAt (fun s : ℝ => G ((s : ℂ) + Complex.I * (w : ℂ)))
      ((pairDerivative m 0 ![x, w, y] 0 : ℂ) - Complex.I * (pairDerivative m 0 ![x, w, y] 1 : ℂ))
      x := by
    have hfun : (fun s : ℝ => G ((s : ℂ) + Complex.I * (w : ℂ))) =
        fun s : ℝ => (m ![s, w, y] 0 : ℂ) - Complex.I * (m ![s, w, y] 1 : ℂ) := by
      funext s; simp [hGdef]
    rw [hfun]
    exact ((KerRealConjCutoffDbar217.hasDerivAt_line0 m hm x w y hy 0).ofReal_comp).sub
      (((KerRealConjCutoffDbar217.hasDerivAt_line0 m hm x w y hy 1).ofReal_comp).const_mul
        Complex.I)
  have hl1 : HasDerivAt (fun s : ℝ => G ((x : ℂ) + Complex.I * (s : ℂ)))
      ((pairDerivative m 1 ![x, w, y] 0 : ℂ) - Complex.I * (pairDerivative m 1 ![x, w, y] 1 : ℂ))
      w := by
    have hfun : (fun s : ℝ => G ((x : ℂ) + Complex.I * (s : ℂ))) =
        fun s : ℝ => (m ![x, s, y] 0 : ℂ) - Complex.I * (m ![x, s, y] 1 : ℂ) := by
      funext s; simp [hGdef]
    rw [hfun]
    exact ((KerRealConjCutoffDbar217.hasDerivAt_line1 m hm x w y hy 0).ofReal_comp).sub
      (((KerRealConjCutoffDbar217.hasDerivAt_line1 m hm x w y hy 1).ofReal_comp).const_mul
        Complex.I)
  rw [KerRealConjCutoffDbar217.fderiv_one_eq_line G x w hd,
    KerRealConjCutoffDbar217.fderiv_I_eq_line G x w hd, hl0.deriv, hl1.deriv]
  push_cast
  linear_combination (-(pairDerivative m 1 ![x, w, y] 1 : ℂ) / 2) * Complex.I_sq

theorem slice_dbar226 (m : SpatialPoint → PairValue) (hm : PairSmooth m)
    (y : ℝ) (hy : 0 < y) (ζ : ℂ) :
    (fderiv ℝ (fun ξ : ℂ => (m ![ξ.re, ξ.im, y] 0 : ℂ) - Complex.I * (m ![ξ.re, ξ.im, y] 1 : ℂ)) ζ 1 +
        Complex.I * fderiv ℝ (fun ξ : ℂ =>
          (m ![ξ.re, ξ.im, y] 0 : ℂ) - Complex.I * (m ![ξ.re, ξ.im, y] 1 : ℂ)) ζ Complex.I) / 2 =
      (((pairDerivative m 0 ![ζ.re, ζ.im, y] 0 + pairDerivative m 1 ![ζ.re, ζ.im, y] 1 : ℝ) : ℂ) +
        Complex.I * ((pairDerivative m 1 ![ζ.re, ζ.im, y] 0 -
          pairDerivative m 0 ![ζ.re, ζ.im, y] 1 : ℝ) : ℂ)) / 2 := by
  have hζ : (ζ.re : ℂ) + Complex.I * (ζ.im : ℂ) = ζ := by
    rw [mul_comm]; exact Complex.re_add_im ζ
  have h := slice_dbar_line m hm y hy ζ.re ζ.im
  rw [hζ] at h
  exact h

/-- Norm of `c₁ + i c₀` scaled by `t⁻¹`, for `t > 0`. -/
theorem norm_scaled_pair (t : ℝ) (ht : 0 < t) (v : PairValue) :
    ‖((t⁻¹ * v 1 : ℝ) : ℂ) + Complex.I * ((t⁻¹ * v 0 : ℝ) : ℂ)‖ = t⁻¹ * ‖v‖ := by
  rw [mul_comm Complex.I, Complex.norm_add_mul_I, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have e : (t⁻¹ * v 1) ^ 2 + (t⁻¹ * v 0) ^ 2 = (t⁻¹) ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 ht.le)]

theorem slice_dbar_bound226 (m : SpatialPoint → PairValue) (hm : PairSmooth m)
    (weight : SpatialPoint → ℝ) (hwpos : ∀ z ∈ spatialH, 0 < weight z)
    (c : SpatialPoint → PairValue)
    (hhor : ∀ z ∈ spatialH,
      pairDerivative m 1 z 0 - pairDerivative m 0 z 1 = (weight z)⁻¹ * c z 0 ∧
      pairDerivative m 0 z 0 + pairDerivative m 1 z 1 = (weight z)⁻¹ * c z 1)
    (y : ℝ) (hy : 0 < y) (ζ : ℂ) :
    weight ![ζ.re, ζ.im, y] *
        ‖(fderiv ℝ (fun ξ : ℂ => (m ![ξ.re, ξ.im, y] 0 : ℂ) - Complex.I * (m ![ξ.re, ξ.im, y] 1 : ℂ)) ζ 1 +
          Complex.I * fderiv ℝ (fun ξ : ℂ =>
            (m ![ξ.re, ξ.im, y] 0 : ℂ) - Complex.I * (m ![ξ.re, ξ.im, y] 1 : ℂ)) ζ Complex.I) / 2‖ ≤
      ‖c ![ζ.re, ζ.im, y]‖ := by
  have hzH : (![ζ.re, ζ.im, y] : SpatialPoint) ∈ spatialH :=
    KerRealConjCutoffDbar217.mem_spatialH_triple ζ.re ζ.im y hy
  obtain ⟨h1, h2⟩ := hhor _ hzH
  have hw := hwpos _ hzH
  rw [slice_dbar226 m hm y hy ζ, h1, h2, norm_div, norm_scaled_pair _ hw]
  have h2n : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2n]
  have hc := norm_nonneg (c ![ζ.re, ζ.im, y])
  have heq : weight ![ζ.re, ζ.im, y] * ((weight ![ζ.re, ζ.im, y])⁻¹ * ‖c ![ζ.re, ζ.im, y]‖ / 2) =
      ‖c ![ζ.re, ζ.im, y]‖ / 2 := by
    field_simp
    ring
  rw [heq]
  linarith

end KerRealKCIntHeightSlice226
