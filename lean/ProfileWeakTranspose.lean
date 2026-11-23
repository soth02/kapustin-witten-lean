import TransposeHelpers

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Input2ProfileWeak456

theorem profile_weak_transpose {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F]
    (A B A' : ℝ → F →L[ℝ] F) (v : ℝ → F) (μ : ℂ)
    (hAc : ContinuousOn A (Set.Ioo (0 : ℝ) 1))
    (hBc : ContinuousOn B (Set.Ioo (0 : ℝ) 1))
    (hA'c : ContinuousOn A' (Set.Ioo (0 : ℝ) 1))
    (hA : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : F, ⟪A b x, y⟫_ℂ = -⟪x, A b y⟫_ℂ)
    (hA' : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : F, ⟪A' b x, y⟫_ℂ = -⟪x, A' b y⟫_ℂ)
    (hB2 : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : F,
      ⟪B b x, y⟫_ℂ - ⟪x, B b y⟫_ℂ = ⟪A' b x, y⟫_ℂ)
    (hv : LocallyIntegrableOn v (Set.Ioo (0 : ℝ) 1))
    (hpair : ∀ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ Set.Ioo (0 : ℝ) 1 → ∀ φ : F,
        ∫ b, ⟪(deriv ξ b) • A b φ + (ξ b) • B b φ, v b⟫_ℂ =
          ∫ b, ⟪(ξ b) • φ, μ • v b⟫_ℂ) :
    ∀ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ Set.Ioo (0 : ℝ) 1 →
        ∫ b, deriv ξ b • A b (v b) =
          -∫ b, ξ b • (μ • v b - B b (v b) + A' b (v b)) := by
  intro ξ hξ hc hs
  haveI : CompleteSpace F := FiniteDimensional.complete ℂ F
  have ha := Input2WeakODE402.WeakLinearODE1445.locallyIntegrableOn_clm_apply A hAc v hv
  have hb := Input2WeakODE402.WeakLinearODE1445.locallyIntegrableOn_clm_apply B hBc v hv
  have hd := Input2WeakODE402.WeakLinearODE1445.locallyIntegrableOn_clm_apply A' hA'c v hv
  have hm : LocallyIntegrableOn (fun b => μ • v b) (Set.Ioo (0 : ℝ) 1) := by
    rw [locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed]
    intro K hK hKc
    exact (hv.integrableOn_compact_subset hK hKc).smul μ
  have hdc : HasCompactSupport (deriv ξ) := hc.mono' (fun x hx => test_deriv_support (subset_tsupport (deriv ξ) hx))
  have iy := Input2WeakODE402.integrable_test_smul ha (hξ.continuous_deriv (by simp)) hdc (test_deriv_support.trans hs)
  have ib := Input2WeakODE402.integrable_test_smul hb hξ.continuous hc hs
  have id := Input2WeakODE402.integrable_test_smul hd hξ.continuous hc hs
  have im := Input2WeakODE402.integrable_test_smul hm hξ.continuous hc hs
  have iff : Integrable (fun b => ξ b • (μ • v b - B b (v b) + A' b (v b))) := by
    simpa only [smul_add, smul_sub] using (im.sub ib).add id
  apply Input2WeakODE402.vector_weak_of_pairing _ _ ξ hξ hc iy iff
  intro φ
  have hp := hpair ξ hξ hc hs φ
  have he : (fun b => ⟪deriv ξ b • A b φ + ξ b • B b φ, v b⟫_ℂ) =
      fun b => ⟪φ, -(deriv ξ b • A b (v b)) + ξ b • B b (v b) - ξ b • A' b (v b)⟫_ℂ := by
    funext b
    by_cases hbi : b ∈ Set.Ioo (0 : ℝ) 1
    · exact transpose_point _ _ _ (hA b hbi) (hA' b hbi) (hB2 b hbi) _ _ _ _
    · have hz : ξ b = 0 := by
        apply Classical.byContradiction
        intro hn
        exact hbi (hs (subset_tsupport ξ (Function.mem_support.mpr hn)))
      have hdz : deriv ξ b = 0 := by
        apply Classical.byContradiction
        intro hn
        exact hbi ((test_deriv_support.trans hs) (subset_tsupport (deriv ξ) (Function.mem_support.mpr hn)))
      simp [hz, hdz]
  rw [he] at hp
  simp_rw [inner_smul_left_eq_smul, ← inner_smul_right_eq_smul] at hp
  rw [PairVector1431Aux.integral_inner_left (show Integrable (fun b => -(deriv ξ b • A b (v b)) + ξ b • B b (v b) - ξ b • A' b (v b)) from (iy.neg.add ib).sub id),
    PairVector1431Aux.integral_inner_left im, integral_sub (f := fun b => -(deriv ξ b • A b (v b)) + ξ b • B b (v b)) (g := fun b => ξ b • A' b (v b)) (iy.neg.add ib) id,
    integral_add (f := fun b => -(deriv ξ b • A b (v b))) (g := fun b => ξ b • B b (v b)) iy.neg ib, integral_neg] at hp
  simp_rw [← PairVector1431Aux.inner_real_smul_right]
  rw [PairVector1431Aux.integral_inner_left iy, PairVector1431Aux.integral_inner_left iff]
  simp_rw [smul_add, smul_sub]
  rw [integral_add (f := fun b => ξ b • μ • v b - ξ b • B b (v b)) (g := fun b => ξ b • A' b (v b)) (im.sub ib) id, integral_sub (f := fun b => ξ b • μ • v b) (g := fun b => ξ b • B b (v b)) im ib]
  simp only [inner_sub_right, inner_add_right, inner_neg_right] at hp ⊢
  linear_combination -hp

end Input2ProfileWeak456
