import TwoRegionEscape

/-! Convert a supplied uniform quantitative estimate into the actual collar
predicate. The scalar estimate itself is a hypothesis, not derived here. -/
noncomputable section
open Set
namespace KWQuantitativeCollarControl
open KWCoordinateLaplacian KWTwoRegionEscape

private theorem coefficient_budget (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    C * (δ / (C + 1)) ≤ δ := by
  have hc : 0 < C + 1 := by linarith
  have he := div_mul_cancel₀ δ (ne_of_gt hc)
  have hn := div_nonneg hδ.le hc.le
  nlinarith

theorem angular_cutoff (C δ β σ₀ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hβ : 0 < β) (hσ₀ : 0 < σ₀) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ σ₀ ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ σ → C * s^β ≤ δ := by
  have hc : 0 < C + 1 := by linarith
  have ht : 0 < δ / (C + 1) := div_pos hδ hc
  let q := (δ / (C + 1)) ^ β⁻¹
  have hq : 0 < q := Real.rpow_pos_of_pos ht _
  refine ⟨min σ₀ q, lt_min hσ₀ hq, min_le_left _ _, ?_⟩
  intro s hs hsmall
  have hsq : s ≤ q := le_trans hsmall (min_le_right _ _)
  have hp : s^β ≤ δ / (C + 1) := by
    have hb := Real.rpow_le_rpow hs hsq hβ.le
    simpa only [q, Real.rpow_inv_rpow ht.le (ne_of_gt hβ)] using hb
  exact le_trans (mul_le_mul_of_nonneg_left hp hC) (coefficient_budget C δ hC hδ)

theorem inverse_radius_cutoff (C a δ : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hδ : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ r : ℝ, R < r → C * (a/r)^2 ≤ δ := by
  have hc : 0 < C + 1 := by linarith
  have ht : 0 < δ / (C + 1) := div_pos hδ hc
  let s := Real.sqrt (δ / (C + 1))
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hs2 : s^2 = δ / (C + 1) := Real.sq_sqrt ht.le
  have ha1 : 0 < a + 1 := by linarith
  refine ⟨(a+1)/s, (div_pos ha1 hs).le, ?_⟩
  intro r hr
  have hr0 : 0 < r := lt_trans (div_pos ha1 hs) hr
  have hmul : a + 1 < r * s := (div_lt_iff₀ hs).mp hr
  have hratio : a/r ≤ s := (div_le_iff₀ hr0).mpr (by nlinarith)
  have hnonneg : 0 ≤ a/r := div_nonneg ha hr0.le
  have hsq : (a/r)^2 ≤ δ / (C + 1) := by nlinarith
  exact le_trans (mul_le_mul_of_nonneg_left hsq hC) (coefficient_budget C δ hC hδ)

theorem quantitative_to_collar_control (Ω : Set Point) (d : Point → ℝ)
    (C a β σ₀ R₀ : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a) (hβ : 0 < β)
    (hσ₀ : 0 < σ₀) (hR₀ : 0 ≤ R₀)
    (hheight : ∀ p ∈ Ω, 0 ≤ p.2.2)
    (hquant : ∀ p ∈ Ω, R₀ < radius p → p.2.2 ≤ σ₀ * radius p →
      |d p| ≤ C * ((a / radius p)^2 + (p.2.2 / radius p)^β)) :
    CollarControl Ω d := by
  intro δ hδ
  have hhalf : 0 < δ / 2 := by linarith
  obtain ⟨σ,hσ,hσσ₀,hangular⟩ := angular_cutoff C (δ/2) β σ₀ hC hhalf hβ hσ₀
  obtain ⟨R₁,hR₁,hradial⟩ := inverse_radius_cutoff C a (δ/2) hC ha hhalf
  refine ⟨σ,hσ,max R₀ R₁,le_trans hR₀ (le_max_left _ _),?_⟩
  intro p hp hr hy
  have hr₀ : R₀ < radius p := lt_of_le_of_lt (le_max_left _ _) hr
  have hr₁ : R₁ < radius p := lt_of_le_of_lt (le_max_right _ _) hr
  have hrpos : 0 < radius p := lt_of_le_of_lt hR₀ hr₀
  have hy₀ : p.2.2 ≤ σ₀ * radius p :=
    le_trans hy (mul_le_mul_of_nonneg_right hσσ₀ hrpos.le)
  have hratio : p.2.2 / radius p ≤ σ := (div_le_iff₀ hrpos).mpr hy
  have hang := hangular (p.2.2 / radius p) (div_nonneg (hheight p hp) hrpos.le) hratio
  have hrad := hradial (radius p) hr₁
  have hbound := hquant p hp hr₀ hy₀
  nlinarith

end KWQuantitativeCollarControl
