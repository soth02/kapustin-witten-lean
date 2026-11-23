import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

open scoped InnerProductSpace BigOperators

namespace Input2B4ShiftGen601

theorem exists_family (f : Fin 4 → Fin 4 → ℝ → ℝ) :
    ∃ F : ℝ → EuclideanSpace ℂ (Fin 4) →L[ℝ] EuclideanSpace ℂ (Fin 4),
      ∀ (b : ℝ) (x : EuclideanSpace ℂ (Fin 4)),
        F b x = (WithLp.equiv 2 (Fin 4 → ℂ)).symm
          (fun i => ∑ j : Fin 4, ((f i j b : ℝ) : ℂ) * x j) := by
  let L : ℝ → EuclideanSpace ℂ (Fin 4) →ₗ[ℝ] EuclideanSpace ℂ (Fin 4) := fun b =>
    { toFun := fun x => (WithLp.equiv 2 (Fin 4 → ℂ)).symm
          (fun i => ∑ j : Fin 4, ((f i j b : ℝ) : ℂ) * x j)
      map_add' := by
        intro x y
        ext i
        simp only [WithLp.equiv_symm_pi_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        ext i
        simp only [WithLp.equiv_symm_pi_apply, PiLp.smul_apply, Complex.real_smul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring }
  exact ⟨fun b => LinearMap.toContinuousLinearMap (L b), fun b x => rfl⟩

/-- Unit families: `G i j` sends `x` to the vector whose only nonzero coordinate is
`x j`, in row `i`. Obtained from `exists_family` applied to the indicator matrix. -/
theorem exists_unit_family :
    ∃ G : Fin 4 → Fin 4 → EuclideanSpace ℂ (Fin 4) →L[ℝ] EuclideanSpace ℂ (Fin 4),
      ∀ (i j : Fin 4) (x : EuclideanSpace ℂ (Fin 4)),
        G i j x = (WithLp.equiv 2 (Fin 4 → ℂ)).symm (fun k => if k = i then x j else 0) := by
  refine ⟨fun i j => Classical.choose
      (exists_family (fun i' j' _ => if i' = i ∧ j' = j then (1 : ℝ) else 0)) 0, ?_⟩
  intro i j x
  rw [Classical.choose_spec
      (exists_family (fun i' j' _ => if i' = i ∧ j' = j then (1 : ℝ) else 0)) 0 x]
  ext k
  simp only [WithLp.equiv_symm_pi_apply]
  by_cases hk : k = i
  · subst hk
    simp only [true_and, if_true]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [hj']
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · simp [hk]

/-- Entrywise decomposition of any family pinned by a coefficient matrix. -/
theorem family_decomp (f : Fin 4 → Fin 4 → ℝ → ℝ)
    (F : ℝ → EuclideanSpace ℂ (Fin 4) →L[ℝ] EuclideanSpace ℂ (Fin 4))
    (hF : ∀ (b : ℝ) (x : EuclideanSpace ℂ (Fin 4)),
      F b x = (WithLp.equiv 2 (Fin 4 → ℂ)).symm
        (fun i => ∑ j : Fin 4, ((f i j b : ℝ) : ℂ) * x j))
    (G : Fin 4 → Fin 4 → EuclideanSpace ℂ (Fin 4) →L[ℝ] EuclideanSpace ℂ (Fin 4))
    (hG : ∀ (i j : Fin 4) (x : EuclideanSpace ℂ (Fin 4)),
      G i j x = (WithLp.equiv 2 (Fin 4 → ℂ)).symm (fun k => if k = i then x j else 0))
    (b : ℝ) :
    F b = ∑ i : Fin 4, ∑ j : Fin 4, f i j b • G i j := by
  have hG' : ∀ (i j : Fin 4) (x : EuclideanSpace ℂ (Fin 4)) (k : Fin 4),
      (G i j x) k = if k = i then x j else 0 := by
    intro i j x k
    rw [hG]
    rfl
  ext x k
  rw [hF]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, hG', WithLp.equiv_symm_pi_apply]
  fin_cases k <;> simp [Complex.real_smul]

theorem family_continuousOn (f : Fin 4 → Fin 4 → ℝ → ℝ)
    (F : ℝ → EuclideanSpace ℂ (Fin 4) →L[ℝ] EuclideanSpace ℂ (Fin 4))
    (hF : ∀ (b : ℝ) (x : EuclideanSpace ℂ (Fin 4)),
      F b x = (WithLp.equiv 2 (Fin 4 → ℂ)).symm
        (fun i => ∑ j : Fin 4, ((f i j b : ℝ) : ℂ) * x j))
    (s : Set ℝ) (hf : ∀ i j : Fin 4, ContinuousOn (f i j) s) :
    ContinuousOn F s := by
  obtain ⟨G, hG⟩ := exists_unit_family
  have hdec : F = fun b => ∑ i : Fin 4, ∑ j : Fin 4, f i j b • G i j :=
    funext (family_decomp f F hF G hG)
  rw [hdec]
  refine continuousOn_finset_sum _ (fun i _ => continuousOn_finset_sum _ (fun j _ => ?_))
  exact (hf i j).smul continuousOn_const

theorem family_hasDerivAt (f f' : Fin 4 → Fin 4 → ℝ → ℝ)
    (F F' : ℝ → EuclideanSpace ℂ (Fin 4) →L[ℝ] EuclideanSpace ℂ (Fin 4))
    (hF : ∀ (b : ℝ) (x : EuclideanSpace ℂ (Fin 4)),
      F b x = (WithLp.equiv 2 (Fin 4 → ℂ)).symm
        (fun i => ∑ j : Fin 4, ((f i j b : ℝ) : ℂ) * x j))
    (hF' : ∀ (b : ℝ) (x : EuclideanSpace ℂ (Fin 4)),
      F' b x = (WithLp.equiv 2 (Fin 4 → ℂ)).symm
        (fun i => ∑ j : Fin 4, ((f' i j b : ℝ) : ℂ) * x j))
    (b : ℝ) (hd : ∀ i j : Fin 4, HasDerivAt (f i j) (f' i j b) b) :
    HasDerivAt F (F' b) b := by
  obtain ⟨G, hG⟩ := exists_unit_family
  have hdec : F = fun b => ∑ i : Fin 4, ∑ j : Fin 4, f i j b • G i j :=
    funext (family_decomp f F hF G hG)
  rw [hdec, family_decomp f' F' hF' G hG b]
  exact HasDerivAt.sum (fun i _ => HasDerivAt.sum (fun j _ => (hd i j).smul_const (G i j)))

theorem family_re_symm (f : Fin 4 → Fin 4 → ℝ → ℝ)
    (F : ℝ → EuclideanSpace ℂ (Fin 4) →L[ℝ] EuclideanSpace ℂ (Fin 4))
    (hF : ∀ (b : ℝ) (x : EuclideanSpace ℂ (Fin 4)),
      F b x = (WithLp.equiv 2 (Fin 4 → ℂ)).symm
        (fun i => ∑ j : Fin 4, ((f i j b : ℝ) : ℂ) * x j))
    (hs : ∀ (b : ℝ) (i j : Fin 4), f i j b = f j i b)
    (b : ℝ) (x y : EuclideanSpace ℂ (Fin 4)) :
    (⟪F b x, y⟫_ℂ).re = (⟪x, F b y⟫_ℂ).re := by
  have h : ⟪F b x, y⟫_ℂ = ⟪x, F b y⟫_ℂ := by
    rw [hF b x, hF b y]
    simp only [PiLp.inner_apply, WithLp.equiv_symm_pi_apply, RCLike.inner_apply, map_sum,
      map_mul, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hs b j i]
    ring
  rw [h]

end Input2B4ShiftGen601
