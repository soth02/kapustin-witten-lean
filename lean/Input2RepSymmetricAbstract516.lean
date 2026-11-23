import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace

namespace Input2RepSymmetricAbstract516

theorem inner_symm_of_representatives
    {α F E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : Submodule ℂ (Lp E 2 μ)) (B : C →ₗ[ℂ] C)
    (P : F → Prop) (rep act : F → α → E)
    (hC : ∀ x : Lp E 2 μ, x ∈ C →
      ∃ f : F, P f ∧ ∃ hi : MemLp (rep f) 2 μ, hi.toLp (rep f) = x)
    (hact : ∀ f : F, P f → MemLp (act f) 2 μ)
    (hBeval : ∀ f : F, P f → ∀ (hi : MemLp (rep f) 2 μ) (ho : MemLp (act f) 2 μ),
      ∃ hx : hi.toLp (rep f) ∈ C, (B ⟨hi.toLp (rep f), hx⟩ : Lp E 2 μ) = ho.toLp (act f))
    (hpair : ∀ f g : F, P f → P g → MemLp (rep f) 2 μ → MemLp (rep g) 2 μ →
      ∫ a, ⟪act f a, rep g a⟫_ℂ ∂μ = ∫ a, ⟪rep f a, act g a⟫_ℂ ∂μ) :
    ∀ u v : C, ⟪(B u : Lp E 2 μ), (v : Lp E 2 μ)⟫_ℂ = ⟪(u : Lp E 2 μ), (B v : Lp E 2 μ)⟫_ℂ := by
  intro u v
  obtain ⟨f, hf, hi, hfu⟩ := hC u u.property
  obtain ⟨g, hg, hj, hgv⟩ := hC v v.property
  have ha := hact f hf
  have hb := hact g hg
  obtain ⟨hxf, hBf⟩ := hBeval f hf hi ha
  obtain ⟨hxg, hBg⟩ := hBeval g hg hj hb
  have hu : (⟨hi.toLp (rep f), hxf⟩ : C) = u := Subtype.ext hfu
  have hv : (⟨hj.toLp (rep g), hxg⟩ : C) = v := Subtype.ext hgv
  have hBu : (B u : Lp E 2 μ) = ha.toLp (act f) := by rw [← hu]; exact hBf
  have hBv : (B v : Lp E 2 μ) = hb.toLp (act g) := by rw [← hv]; exact hBg
  rw [hBu, hBv, ← hfu, ← hgv, L2.inner_def, L2.inner_def]
  calc
    _ = ∫ a, ⟪act f a, rep g a⟫_ℂ ∂μ := by
      apply integral_congr_ae
      filter_upwards [ha.coeFn_toLp, hj.coeFn_toLp] with a ha hj
      rw [ha, hj]
    _ = ∫ a, ⟪rep f a, act g a⟫_ℂ ∂μ := hpair f g hf hg hi hj
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hi.coeFn_toLp, hb.coeFn_toLp] with a hi hb
      rw [hi, hb]

theorem inner_diag_im_zero_of_representatives
    {α F E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : Submodule ℂ (Lp E 2 μ)) (B : C →ₗ[ℂ] C)
    (P : F → Prop) (rep act : F → α → E)
    (hC : ∀ x : Lp E 2 μ, x ∈ C →
      ∃ f : F, P f ∧ ∃ hi : MemLp (rep f) 2 μ, hi.toLp (rep f) = x)
    (hact : ∀ f : F, P f → MemLp (act f) 2 μ)
    (hBeval : ∀ f : F, P f → ∀ (hi : MemLp (rep f) 2 μ) (ho : MemLp (act f) 2 μ),
      ∃ hx : hi.toLp (rep f) ∈ C, (B ⟨hi.toLp (rep f), hx⟩ : Lp E 2 μ) = ho.toLp (act f))
    (hpair : ∀ f g : F, P f → P g → MemLp (rep f) 2 μ → MemLp (rep g) 2 μ →
      ∫ a, ⟪act f a, rep g a⟫_ℂ ∂μ = ∫ a, ⟪rep f a, act g a⟫_ℂ ∂μ) :
    ∀ u : C, (⟪(B u : Lp E 2 μ), (u : Lp E 2 μ)⟫_ℂ).im = 0 := by
  intro u
  have hs := inner_symm_of_representatives C B P rep act hC hact hBeval hpair u u
  have hc : starRingEnd ℂ (⟪(B u : Lp E 2 μ), (u : Lp E 2 μ)⟫_ℂ) =
      ⟪(B u : Lp E 2 μ), (u : Lp E 2 μ)⟫_ℂ := by
    rw [inner_conj_symm]
    exact hs.symm
  exact Complex.conj_eq_iff_im.mp hc

end Input2RepSymmetricAbstract516
