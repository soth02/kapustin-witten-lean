import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
set_option autoImplicit false
set_option maxHeartbeats 1600000
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Input2B4Yeq534

theorem gamma_skew {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Γ : K →L[ℂ] K) (hi : ∀ x, ‖Γ x‖ = ‖x‖) (hs : ∀ x, Γ (Γ x) = -x)
    (x y : K) : ⟪Γ x, y⟫_ℂ = -⟪x, Γ y⟫_ℂ := by
  let G : K →ₗᵢ[ℂ] K := ⟨Γ.toLinearMap, hi⟩
  have h := G.inner_map_map x (Γ y)
  change ⟪Γ x, Γ (Γ y)⟫_ℂ = ⟪x, Γ y⟫_ℂ at h
  rw [hs, inner_neg_right] at h
  exact neg_eq_iff_eq_neg.mp h

theorem scaled_anticomm {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (B : K →ₗ.[ℂ] K) (Γ T : K →L[ℂ] K) (β : ℝ) (hb : 0 < β)
    (hd : ∀ v : B.domain, Γ (v : K) ∈ B.domain)
    (ha : ∀ v : B.domain, B ⟨Γ (v : K), hd v⟩ = -Γ (B v))
    (ht : ∀ w, ∃ hw : T w ∈ B.domain, B ⟨T w, hw⟩ = (β : ℂ) • w)
    (htb : ∀ v : B.domain, T (B v) = (β : ℂ) • (v : K))
    (w : K) : Γ (T w) = -T (Γ w) := by
  obtain ⟨hw, hh⟩ := ht w
  have ha' := ha ⟨T w, hw⟩
  rw [hh, map_smul] at ha'
  have h := htb ⟨Γ (T w), hd ⟨T w, hw⟩⟩
  rw [ha', map_neg, map_smul] at h
  have hne : (β : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hb
  apply (smul_right_injective _ hne)
  simpa only [smul_neg] using h.symm

theorem integrable_test {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {ρ : ℝ} {u : ℝ → K} (hu : LocallyIntegrableOn u (Set.Ioo 0 ρ))
    {a : ℝ → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    (hs : tsupport a ⊆ Set.Ioo 0 ρ) (T : K →L[ℂ] K) (w : K) :
    IntegrableOn (fun R => (a R : ℂ) * ⟪w, T (u R)⟫_ℂ) (Set.Ioo 0 ρ) := by
  have hi := hu.integrableOn_compact_subset hs hc
  have hiw : Integrable ((tsupport a).indicator u) :=
    (integrable_indicator_iff (isClosed_tsupport a).measurableSet).2 hi
  have hp := hiw.smul_of_top_right (ha.memLp_top_of_hasCompactSupport hc volume)
  have hi' : Integrable (fun R => a R • u R) := by
    convert hp using 1
    funext R
    by_cases hR : R ∈ tsupport a
    · simp [Set.indicator_of_mem hR]
    · simp [Set.indicator_of_not_mem hR, image_eq_zero_of_nmem_tsupport hR]
  have hh := (innerSL ℂ w).integrable_comp (T.integrable_comp hi')
  change Integrable (fun R => ⟪w, T (a R • u R)⟫_ℂ) at hh
  have heq (R : ℝ) : T (a R • u R) = a R • T (u R) :=
    (T.restrictScalars ℝ).map_smul (a R) (u R)
  have hion : IntegrableOn (fun R => ⟪w, T (a R • u R)⟫_ℂ) (Set.Ioo 0 ρ) :=
    hh.integrableOn
  convert hion using 1
  funext R
  rw [heq, ← Complex.coe_smul, inner_smul_right]

theorem weak_Y_equation {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K]
    (B : K →ₗ.[ℂ] K) (Γ : K →L[ℂ] K) (hΓiso : ∀ x : K, ‖Γ x‖ = ‖x‖)
    (hΓsq : ∀ x : K, Γ (Γ x) = -x)
    (hΓdom : ∀ v : B.domain, Γ (v : K) ∈ B.domain)
    (hanti : ∀ v : B.domain, B ⟨Γ (v : K), hΓdom v⟩ = -Γ (B v))
    (β : ℝ) (hβ : 0 < β) (T : K →L[ℂ] K)
    (hTdom : ∀ w : K, ∃ hw : T w ∈ B.domain, B ⟨T w, hw⟩ = (β : ℂ) • w)
    (hTB : ∀ v : B.domain, T (B v) = (β : ℂ) • (v : K))
    (hTs : ∀ w₁ w₂ : K, ⟪T w₁, w₂⟫_ℂ = ⟪w₁, T w₂⟫_ℂ)
    (ρ : ℝ) (M : ℝ → B.domain →ₗ[ℂ] K) (N : ℝ → K →L[ℂ] K)
    (hN : ∀ R ∈ Set.Ioo 0 ρ, ∀ (w : K) (hw : T w ∈ B.domain) (y : K),
      ⟪w, N R y⟫_ℂ = ⟪M R ⟨T w, hw⟩, y⟫_ℂ)
    (u f : ℝ → K) (hu : LocallyIntegrableOn u (Set.Ioo 0 ρ))
    (hW : ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 ρ →
      ∀ v : B.domain,
        IntegrableOn (fun R => ⟪Γ (deriv φ R • (v : K) + (φ R / R) • B v) +
          (φ R / R) • M R v, u R⟫_ℂ) (Set.Ioo 0 ρ) ∧
        IntegrableOn (fun R => ⟪φ R • (v : K), f R⟫_ℂ) (Set.Ioo 0 ρ) ∧
        ∫ R in Set.Ioo 0 ρ, ⟪Γ (deriv φ R • (v : K) + (φ R / R) • B v) +
          (φ R / R) • M R v, u R⟫_ℂ = ∫ R in Set.Ioo 0 ρ, ⟪φ R • (v : K), f R⟫_ℂ) :
    ∀ (w : K) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 ρ →
      IntegrableOn (fun R => ((deriv φ R : ℝ) : ℂ) * ⟪w, T (u R)⟫_ℂ) (Set.Ioo 0 ρ) ∧
      IntegrableOn (fun R => (φ R : ℂ) * ⟪w, Γ (T (f R)) - ((β / R : ℝ) : ℂ) • u R -
        ((1 / R : ℝ) : ℂ) • Γ (N R (u R))⟫_ℂ) (Set.Ioo 0 ρ) ∧
      ∫ R in Set.Ioo 0 ρ, ((deriv φ R : ℝ) : ℂ) * ⟪w, T (u R)⟫_ℂ =
        -∫ R in Set.Ioo 0 ρ, (φ R : ℂ) * ⟪w, Γ (T (f R)) - ((β / R : ℝ) : ℂ) • u R -
          ((1 / R : ℝ) : ℂ) • Γ (N R (u R))⟫_ℂ := by
  intro w φ hφ hc hs
  have ht := scaled_anticomm B Γ T β hβ hΓdom hanti hTdom hTB
  have hg := gamma_skew Γ hΓiso hΓsq
  obtain ⟨hv, hBv⟩ := hTdom (-Γ w)
  let v : B.domain := ⟨T (-Γ w), hv⟩
  have hgv : Γ (v : K) = -T w := by
    change Γ (T (-Γ w)) = -T w
    simp only [map_neg, ht, hΓsq, neg_neg]
  have hvf (y : K) : ⟪(v : K), y⟫_ℂ = ⟪w, Γ (T y)⟫_ℂ := by
    change ⟪T (-Γ w), y⟫_ℂ = _
    rw [hTs, inner_neg_left, hg, neg_neg]
  have hgb : Γ (B v) = (β : ℂ) • w := by
    rw [show B v = (β : ℂ) • (-Γ w) from hBv, map_smul, map_neg, hΓsq, neg_neg]
  have hmv (R : ℝ) (hR : R ∈ Set.Ioo 0 ρ) (y : K) :
      ⟪M R v, y⟫_ℂ = ⟪w, Γ (N R y)⟫_ℂ := by
    rw [← hN R hR (-Γ w) hv y, inner_neg_left, hg, neg_neg]
  let ψ : ℝ → ℂ := fun R => (φ R : ℂ)
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp hφ
  have hψc : HasCompactSupport ψ :=
    hc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  have hψs : tsupport ψ ⊆ Set.Ioo 0 ρ := by
    apply Set.Subset.trans _ hs
    apply closure_mono
    intro R hR
    simpa [Function.mem_support, ψ] using hR
  have hdψ (R : ℝ) : deriv ψ R = ((deriv φ R : ℝ) : ℂ) :=
    ((hφ.differentiable (by simp)).differentiableAt.hasDerivAt.ofReal_comp).deriv
  obtain ⟨hAi, hFi, he⟩ := hW ψ hψ hψc hψs v
  let D : ℝ → ℂ := fun R => ((deriv φ R : ℝ) : ℂ) * ⟪w, T (u R)⟫_ℂ
  let Q : ℝ → ℂ := fun R => (φ R : ℂ) * ⟪w,
    Γ (T (f R)) - ((β / R : ℝ) : ℂ) • u R -
      ((1 / R : ℝ) : ℂ) • Γ (N R (u R))⟫_ℂ
  let A : ℝ → ℂ := fun R => ⟪Γ (deriv ψ R • (v : K) + (ψ R / R) • B v) +
    (ψ R / R) • M R v, u R⟫_ℂ
  let F : ℝ → ℂ := fun R => ⟪ψ R • (v : K), f R⟫_ℂ
  have hpoint (R : ℝ) (hR : R ∈ Set.Ioo 0 ρ) : Q R = F R - A R - D R := by
    dsimp [Q, F, A, D]
    rw [map_add, map_smul, map_smul, hgv, hgb]
    simp only [inner_add_left, inner_smul_left, inner_neg_left, inner_sub_right,
      inner_smul_right, hdψ, ψ, map_div₀, Complex.conj_ofReal, hvf, hmv R hR,
      Complex.ofReal_div, Complex.ofReal_one]
    simp only [← Complex.coe_smul, inner_smul_right, hTs, Complex.ofReal_mul,
      Complex.ofReal_inv]
    push_cast
    ring
  have hDi : IntegrableOn D (Set.Ioo 0 ρ) := by
    apply integrable_test hu (hφ.continuous_deriv (by simp)) hc.deriv _ T w
    exact (closure_minimal support_deriv_subset (isClosed_tsupport φ)).trans hs
  have hQi : IntegrableOn Q (Set.Ioo 0 ρ) :=
    ((hFi.sub hAi).sub hDi).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with R hR
      exact (hpoint R hR).symm)
  refine ⟨hDi, hQi, ?_⟩
  change (∫ R in Set.Ioo 0 ρ, D R) = -(∫ R in Set.Ioo 0 ρ, Q R)
  have hi : (∫ R in Set.Ioo 0 ρ, Q R) =
      (∫ R in Set.Ioo 0 ρ, F R) - (∫ R in Set.Ioo 0 ρ, A R) -
      (∫ R in Set.Ioo 0 ρ, D R) := by
    calc
      _ = ∫ R in Set.Ioo 0 ρ, (F R - A R) - D R :=
        setIntegral_congr_fun measurableSet_Ioo hpoint
      _ = (∫ R in Set.Ioo 0 ρ, F R - A R) - (∫ R in Set.Ioo 0 ρ, D R) :=
        integral_sub (hFi.sub hAi) hDi
      _ = _ := by congr 1; exact integral_sub hFi hAi
  rw [hi, show (∫ R in Set.Ioo 0 ρ, A R) = (∫ R in Set.Ioo 0 ρ, F R) from he]
  ring


end Input2B4Yeq534
