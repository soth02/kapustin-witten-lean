import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped InnerProductSpace

namespace Input2B4Pointwise530

lemma contraction {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : K →L[ℂ] K) (hT : ‖T‖ ≤ 1) (u : K) : ‖T u‖ ≤ ‖u‖ := by
  calc
    ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg u)
    _ = ‖u‖ := one_mul _

lemma pairing_bound {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (u v : K) : |(⟪u, v⟫_ℂ).re| ≤ ‖u‖ * ‖v‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm u v)

theorem energy_bound {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : K →L[ℂ] K) (hT : ‖T‖ ≤ 1) (u : K) :
    -‖u‖ ^ 2 ≤ (⟪u, T u⟫_ℂ).re ∧ (⟪u, T u⟫_ℂ).re ≤ ‖u‖ ^ 2 := by
  apply abs_le.mp
  calc
    |(⟪u, T u⟫_ℂ).re| ≤ ‖u‖ * ‖T u‖ := pairing_bound _ _
    _ ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_left (contraction T hT u) (norm_nonneg u)
    _ = ‖u‖ ^ 2 := (pow_two _).symm

theorem relative_bound {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (B : K →ₗ.[ℂ] K) (M : B.domain → K) (δ β : ℝ) (hδ : 0 ≤ δ) (hβ : 0 ≤ β)
    (hMb : ∀ v : B.domain, ‖M v‖ ≤ δ * (‖B v‖ + ‖(v : K)‖))
    (T : K →L[ℂ] K) (hT : ‖T‖ ≤ 1)
    (hTdom : ∀ w : K, ∃ hw : T w ∈ B.domain, B ⟨T w, hw⟩ = (β : ℂ) • w) :
    ∀ (w : K) (hw : T w ∈ B.domain), ‖M ⟨T w, hw⟩‖ ≤ δ * (β + 1) * ‖w‖ := by
  intro w hw
  obtain ⟨hw', he⟩ := hTdom w
  have he' : B ⟨T w, hw⟩ = (β : ℂ) • w := he
  have hn : ‖B ⟨T w, hw⟩‖ = β * ‖w‖ := by
    rw [he', norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ]
  calc
    ‖M ⟨T w, hw⟩‖ ≤ δ * (‖B ⟨T w, hw⟩‖ + ‖T w‖) := hMb _
    _ ≤ δ * (β * ‖w‖ + ‖w‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_of_eq hn) (contraction T hT w)) hδ
    _ = δ * (β + 1) * ‖w‖ := by ring

theorem pointwise_comparison {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T Γ N : K →L[ℂ] K) (hT : ‖T‖ ≤ 1) (hΓ : ∀ v : K, ‖Γ v‖ = ‖v‖)
    (β ε R : ℝ) (hR : 0 < R) (hN : ‖N‖ ≤ ε) (u f : K) :
    2 * (⟪u, Γ (T f) - ((β / R : ℝ) : ℂ) • u - ((1 / R : ℝ) : ℂ) • Γ (N u)⟫_ℂ).re ≤
      -(2 * (β - ε)) * ‖u‖ ^ 2 / R + 2 * ‖u‖ * ‖f‖ := by
  have hf : (⟪u, Γ (T f)⟫_ℂ).re ≤ ‖u‖ * ‖f‖ := by
    calc
      _ ≤ |(⟪u, Γ (T f)⟫_ℂ).re| := le_abs_self _
      _ ≤ ‖u‖ * ‖Γ (T f)‖ := pairing_bound _ _
      _ = ‖u‖ * ‖T f‖ := by rw [hΓ]
      _ ≤ ‖u‖ * ‖f‖ := mul_le_mul_of_nonneg_left (contraction T hT f) (norm_nonneg u)
  have hn : ‖N u‖ ≤ ε * ‖u‖ :=
    (N.le_opNorm u).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg u))
  have hp : -(ε * ‖u‖ ^ 2) ≤ (⟪u, Γ (N u)⟫_ℂ).re := by
    have hh := (abs_le.mp (pairing_bound u (Γ (N u)))).1
    rw [hΓ] at hh
    have hm := mul_le_mul_of_nonneg_left hn (norm_nonneg u)
    nlinarith
  have hr : 0 ≤ 1 / R := le_of_lt (one_div_pos.mpr hR)
  have hm := mul_le_mul_of_nonneg_left hp hr
  have hs : (⟪u, Γ (T f) - ((β / R : ℝ) : ℂ) • u - ((1 / R : ℝ) : ℂ) • Γ (N u)⟫_ℂ).re =
      (⟪u, Γ (T f)⟫_ℂ).re - (β / R) * ‖u‖ ^ 2 - (1 / R) * (⟪u, Γ (N u)⟫_ℂ).re := by
    simp only [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) u]
    rfl
  rw [hs]
  have hid : -(2 * (β - ε)) * ‖u‖ ^ 2 / R =
      -2 * (β / R) * ‖u‖ ^ 2 + 2 * (1 / R) * (ε * ‖u‖ ^ 2) := by ring
  rw [hid]
  linarith

end Input2B4Pointwise530
