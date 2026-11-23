import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option autoImplicit false

open scoped ContDiff BigOperators

namespace Input2BasisDecomp558

/-- The real coordinate functional at index `i`: real or imaginary part of coordinate `i.1`. -/
lemma coord_eq_clm (i : (Fin 8 × Fin 3) × Bool) (w : EuclideanSpace ℂ (Fin 8 × Fin 3)) :
    (if i.2 then (w i.1).im else (w i.1).re) =
      (if i.2 then Complex.imCLM.comp ((EuclideanSpace.proj i.1).restrictScalars ℝ)
        else Complex.reCLM.comp ((EuclideanSpace.proj i.1).restrictScalars ℝ)) w := by
  by_cases h : i.2 <;> simp [h, EuclideanSpace.proj]

/-- Pointwise real-coordinate expansion of a vector of `EuclideanSpace ℂ (Fin 8 × Fin 3)`. -/
lemma expand (w : EuclideanSpace ℂ (Fin 8 × Fin 3)) :
    ∑ i : (Fin 8 × Fin 3) × Bool,
      (if i.2 then (w i.1).im else (w i.1).re) •
        (if i.2 then EuclideanSpace.single i.1 Complex.I
          else EuclideanSpace.single i.1 (1 : ℂ)) = w := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  ext j
  have hsum : ∀ (f : Fin 8 × Fin 3 → EuclideanSpace ℂ (Fin 8 × Fin 3)),
      (∑ a, f a) j = ∑ a, f a j := by
    intro f
    exact map_sum (EuclideanSpace.proj (𝕜 := ℂ) j) f Finset.univ
  rw [hsum]
  simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
  rw [Finset.sum_eq_single j]
  · simp only [if_true]
    apply Complex.ext <;> simp
  · intro a _ ha
    have : ¬ (j = a) := fun h => ha h.symm
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Chain rule for a continuous `ℝ`-linear functional after a curve, at a point of
differentiability. -/
lemma deriv_clm_comp (L : EuclideanSpace ℂ (Fin 8 × Fin 3) →L[ℝ] ℝ)
    (v : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3)) {b : ℝ} (hvd : HasDerivAt v (deriv v b) b) :
    deriv (fun b' : ℝ => L (v b')) b = L (deriv v b) := by
  have h := (L.hasFDerivAt (x := v b)).comp_hasDerivAt b hvd
  exact h.deriv

theorem basis_decomp (v : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3)) (hv : ContDiff ℝ ∞ v) :
    (∀ i : (Fin 8 × Fin 3) × Bool,
      ContDiff ℝ ∞ (fun b : ℝ => if i.2 then (v b i.1).im else (v b i.1).re) ∧
      tsupport (fun b : ℝ => if i.2 then (v b i.1).im else (v b i.1).re) ⊆ tsupport v) ∧
    (∀ b : ℝ, ∑ i : (Fin 8 × Fin 3) × Bool,
      (if i.2 then (v b i.1).im else (v b i.1).re) •
        (if i.2 then EuclideanSpace.single i.1 Complex.I
          else EuclideanSpace.single i.1 (1 : ℂ)) = v b) ∧
    (∀ b : ℝ, ∑ i : (Fin 8 × Fin 3) × Bool,
      deriv (fun b' : ℝ => if i.2 then (v b' i.1).im else (v b' i.1).re) b •
        (if i.2 then EuclideanSpace.single i.1 Complex.I
          else EuclideanSpace.single i.1 (1 : ℂ)) = deriv v b) ∧
    (∀ (A B : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 8 × Fin 3))
      (b : ℝ),
      ∑ i : (Fin 8 × Fin 3) × Bool,
        (deriv (fun b' : ℝ => if i.2 then (v b' i.1).im else (v b' i.1).re) b •
            A b (if i.2 then EuclideanSpace.single i.1 Complex.I
              else EuclideanSpace.single i.1 (1 : ℂ)) +
          (if i.2 then (v b i.1).im else (v b i.1).re) •
            B b (if i.2 then EuclideanSpace.single i.1 Complex.I
              else EuclideanSpace.single i.1 (1 : ℂ))) =
        A b (deriv v b) + B b (v b)) := by
  -- the coefficient maps are CLMs composed with `v`
  have hfun : ∀ i : (Fin 8 × Fin 3) × Bool,
      (fun b : ℝ => if i.2 then (v b i.1).im else (v b i.1).re) =
        fun b : ℝ => (if i.2 then Complex.imCLM.comp ((EuclideanSpace.proj i.1).restrictScalars ℝ)
          else Complex.reCLM.comp ((EuclideanSpace.proj i.1).restrictScalars ℝ)) (v b) := by
    intro i
    funext b
    exact coord_eq_clm i (v b)
  have hderiv : ∀ (i : (Fin 8 × Fin 3) × Bool) (b : ℝ),
      deriv (fun b' : ℝ => if i.2 then (v b' i.1).im else (v b' i.1).re) b =
        (if i.2 then ((deriv v b) i.1).im else ((deriv v b) i.1).re) := by
    intro i b
    rw [hfun i, coord_eq_clm i (deriv v b)]
    have hvd : HasDerivAt v (deriv v b) b :=
      ((hv.differentiable (by simp)) b).hasDerivAt
    exact deriv_clm_comp _ v hvd
  have h2 : ∀ b : ℝ, ∑ i : (Fin 8 × Fin 3) × Bool,
      (if i.2 then (v b i.1).im else (v b i.1).re) •
        (if i.2 then EuclideanSpace.single i.1 Complex.I
          else EuclideanSpace.single i.1 (1 : ℂ)) = v b := fun b => expand (v b)
  have h3 : ∀ b : ℝ, ∑ i : (Fin 8 × Fin 3) × Bool,
      deriv (fun b' : ℝ => if i.2 then (v b' i.1).im else (v b' i.1).re) b •
        (if i.2 then EuclideanSpace.single i.1 Complex.I
          else EuclideanSpace.single i.1 (1 : ℂ)) = deriv v b := by
    intro b
    simp only [hderiv]
    exact expand (deriv v b)
  refine ⟨?_, h2, h3, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rw [hfun i]
      exact (ContinuousLinearMap.contDiff _).comp hv
    · apply closure_mono
      intro b hb
      simp only [Function.mem_support] at hb ⊢
      intro h0
      apply hb
      simp [h0]
  · intro A B b
    rw [Finset.sum_add_distrib]
    have hA : ∑ i : (Fin 8 × Fin 3) × Bool,
        deriv (fun b' : ℝ => if i.2 then (v b' i.1).im else (v b' i.1).re) b •
          A b (if i.2 then EuclideanSpace.single i.1 Complex.I
            else EuclideanSpace.single i.1 (1 : ℂ)) = A b (deriv v b) := by
      conv_rhs => rw [← h3 b]
      rw [map_sum]
      simp only [map_smul]
    have hB : ∑ i : (Fin 8 × Fin 3) × Bool,
        (if i.2 then (v b i.1).im else (v b i.1).re) •
          B b (if i.2 then EuclideanSpace.single i.1 Complex.I
            else EuclideanSpace.single i.1 (1 : ℂ)) = B b (v b) := by
      conv_rhs => rw [← h2 b]
      rw [map_sum]
      simp only [map_smul]
    rw [hA, hB]

end Input2BasisDecomp558
