import Input2B4Nop534
import Input2NOrbit1535
import Input2NAction1535
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped InnerProductSpace
namespace Input2NFamily1537

theorem adjoint_family_l2 {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (B : K →ₗ.[ℂ] K) (δ β : ℝ) (hδ : 0 ≤ δ) (hβ : 0 ≤ β)
    (T : K →L[ℂ] K) (hT : ‖T‖ ≤ 1)
    (hTdom : ∀ w : K, ∃ hw : T w ∈ B.domain,
      B ⟨T w, hw⟩ = (β : ℂ) • w)
    (ρ : ℝ) (hρ : 0 < ρ) (M : ℝ → B.domain →ₗ[ℂ] K)
    (hMb : ∀ R ∈ Set.Ioo 0 ρ, ∀ v : B.domain,
      ‖M R v‖ ≤ δ * (‖B v‖ + ‖(v : K)‖))
    (hMc : ∀ v : B.domain, ContinuousOn (fun R => M R v) (Set.Ioo 0 ρ)) :
    ∃ N : ℝ → K →L[ℂ] K,
      (∀ R, R ∉ Set.Ioo 0 ρ → N R = 0) ∧
      (∀ R ∈ Set.Ioo 0 ρ, ‖N R‖ ≤ δ * (β + 1)) ∧
      (∀ R ∈ Set.Ioo 0 ρ, ∀ (w : K) (hw : T w ∈ B.domain) (y : K),
        ⟪w, N R y⟫_ℂ = ⟪M R ⟨T w, hw⟩, y⟫_ℂ) ∧
      (∀ N' : ℝ → K →L[ℂ] K,
        (∀ R ∈ Set.Ioo 0 ρ, ∀ (w : K) (hw : T w ∈ B.domain) (y : K),
          ⟪w, N' R y⟫_ℂ = ⟪M R ⟨T w, hw⟩, y⟫_ℂ) →
        ∀ R ∈ Set.Ioo 0 ρ, N' R = N R) ∧
      (∀ (u : ℝ → K) (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 ρ))),
        AEStronglyMeasurable (fun R => N R (u R))
          (volume.restrict (Set.Ioo 0 ρ)) ∧
        MemLp (fun R => N R (u R)) 2 (volume.restrict (Set.Ioo 0 ρ)) ∧
        eLpNorm (fun R => N R (u R)) 2 (volume.restrict (Set.Ioo 0 ρ)) ≤
          ENNReal.ofReal (δ * (β + 1)) *
            eLpNorm u 2 (volume.restrict (Set.Ioo 0 ρ))) := by
  classical
  have hC : 0 ≤ δ * (β + 1) := mul_nonneg hδ (by positivity)
  have hex := fun R (hR : R ∈ Set.Ioo 0 ρ) =>
    Input2B4Nop534.adjoint_of_relative B (M R) δ β hδ hβ (hMb R hR) T hT hTdom
  let N : ℝ → K →L[ℂ] K := fun R =>
    if hR : R ∈ Set.Ioo 0 ρ then (hex R hR).choose else 0
  have hb : ∀ R ∈ Set.Ioo 0 ρ, ‖N R‖ ≤ δ * (β + 1) := by
    intro R hR
    simpa only [N, dif_pos hR] using (hex R hR).choose_spec.1
  have hp : ∀ R ∈ Set.Ioo 0 ρ, ∀ (w : K) (hw : T w ∈ B.domain) (y : K),
      ⟪w, N R y⟫_ℂ = ⟪M R ⟨T w, hw⟩, y⟫_ℂ := by
    intro R hR w hw y
    simpa only [N, dif_pos hR] using (hex R hR).choose_spec.2 w hw y
  refine ⟨N, ?_, hb, hp, ?_, ?_⟩
  · intro R hR
    simp only [N, dif_neg hR]
  · intro N' hp' R hR
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro w
    exact (hp' R hR w (hTdom w).choose y).trans
      (hp R hR w (hTdom w).choose y).symm
  · intro u hu
    have horbit : ∀ y : K, AEStronglyMeasurable (fun R => N R y)
        (volume.restrict (Set.Ioo 0 ρ)) := by
      intro y
      apply Input2NOrbit1535.orbit_measurable ρ hρ
      intro w
      have hc : ContinuousOn (fun R => ⟪M R ⟨T w, (hTdom w).choose⟩, y⟫_ℂ)
          (Set.Ioo 0 ρ) := (hMc ⟨T w, (hTdom w).choose⟩).inner continuousOn_const
      apply hc.congr
      intro R hR
      exact hp R hR w (hTdom w).choose y
    have hab : ∀ᵐ R ∂(volume.restrict (Set.Ioo 0 ρ)), ‖N R‖ ≤ δ * (β + 1) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with R hR
      exact hb R hR
    have hm := Input2NAction1535.action_measurable _ N _ hC hab horbit u hu.1
    have hd : ∀ᵐ R ∂(volume.restrict (Set.Ioo 0 ρ)),
        ‖N R (u R)‖ ≤ ‖((δ * (β + 1) : ℝ) : ℂ) • u R‖ := by
      filter_upwards [hab] with R hR
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
      exact ((N R).le_opNorm (u R)).trans
        (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
    refine ⟨hm, (hu.const_smul ((δ * (β + 1) : ℝ) : ℂ)).of_le hm hd, ?_⟩
    calc
      eLpNorm (fun R => N R (u R)) 2 _ ≤
          eLpNorm (((δ * (β + 1) : ℝ) : ℂ) • u) 2 _ := eLpNorm_mono_ae hd
      _ = _ := by
        rw [eLpNorm_const_smul]
        congr 1
        rw [← ofReal_norm_eq_enorm]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]


theorem same_family_memLp {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (B : K →ₗ.[ℂ] K) (δ β : ℝ) (hδ : 0 ≤ δ) (hβ : 0 ≤ β)
    (T : K →L[ℂ] K) (hT : ‖T‖ ≤ 1)
    (hTdom : ∀ w : K, ∃ hw : T w ∈ B.domain,
      B ⟨T w, hw⟩ = (β : ℂ) • w)
    (ρ : ℝ) (hρ : 0 < ρ) (M : ℝ → B.domain →ₗ[ℂ] K)
    (hMb : ∀ R ∈ Set.Ioo 0 ρ, ∀ v : B.domain,
      ‖M R v‖ ≤ δ * (‖B v‖ + ‖(v : K)‖))
    (hMc : ∀ v : B.domain, ContinuousOn (fun R => M R v) (Set.Ioo 0 ρ))
    (N : ℝ → K →L[ℂ] K)
    (hN : ∀ R ∈ Set.Ioo 0 ρ, ∀ (w : K) (hw : T w ∈ B.domain) (y : K),
      ⟪w, N R y⟫_ℂ = ⟪M R ⟨T w, hw⟩, y⟫_ℂ)
    (u : ℝ → K) (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 ρ))) :
    MemLp (fun R => N R (u R)) 2 (volume.restrict (Set.Ioo 0 ρ)) := by
  obtain ⟨N₀, _, _, _, huniq, hLp⟩ :=
    adjoint_family_l2 B δ β hδ hβ T hT hTdom ρ hρ M hMb hMc
  have heq := huniq N hN
  apply (hLp u hu).2.1.ae_eq
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with R hR
  rw [heq R hR]


end Input2NFamily1537
