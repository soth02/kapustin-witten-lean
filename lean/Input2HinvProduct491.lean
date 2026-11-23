import Input2HinvOneD491
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false

open MeasureTheory

namespace Input2HinvProduct491

theorem shift_invariant_ae_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ × ℝ → E) (hh : StronglyMeasurable h)
    (hinv : ∀ t : ℝ, ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).restrict
      (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ))), h (p.1, p.2 + t) = h p) :
    ∀ᵐ b ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)), ∀ᵐ θ ∂(volume : Measure ℝ),
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))),
        h (b, θ + t) = h (b, θ) := by
  -- the equality set in (p, t) is measurable (strong measurability of both sides)
  have hshift : Measurable (fun q : (ℝ × ℝ) × ℝ => ((q.1.1, q.1.2 + q.2) : ℝ × ℝ)) := by
    fun_prop
  have hS : MeasurableSet {q : (ℝ × ℝ) × ℝ | h (q.1.1, q.1.2 + q.2) = h q.1} :=
    StronglyMeasurable.measurableSet_eq_fun (hh.comp_measurable hshift)
      (hh.comp_measurable measurable_fst)
  -- every fixed shift: a.e. t (trivially, since it holds for all t), a.e. p
  have h1 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))),
      ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).restrict
        (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ))), h (p.1, p.2 + t) = h p :=
    Filter.Eventually.of_forall hinv
  -- exchange the two a.e. quantifiers on the measurable set
  have h2 : ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).restrict
        (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ))),
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))),
        h (p.1, p.2 + t) = h p :=
    (Measure.ae_ae_comm
      (p := fun (p : ℝ × ℝ) (t : ℝ) => h (p.1, p.2 + t) = h p) hS).mpr h1
  -- identify the restricted planar measure with a product measure
  rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at h2
  -- and split the product a.e. statement into nested a.e. statements
  exact Measure.ae_ae_of_ae_prod h2

theorem ae_eq_angular_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : ℝ × ℝ → E) (hh : StronglyMeasurable h)
    (hper : ∀ b θ : ℝ, h (b, θ + 2 * Real.pi) = h (b, θ))
    (hinv : ∀ t : ℝ, ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).restrict
      (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ))), h (p.1, p.2 + t) = h p) :
    ∀ᵐ b ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)), ∀ᵐ θ ∂(volume : Measure ℝ),
      h (b, θ) = (2 * Real.pi)⁻¹ • ∫ s in (0 : ℝ)..(2 * Real.pi), h (b, s) := by
  filter_upwards [shift_invariant_ae_ae h hh hinv] with b hb
  exact Input2HinvOneD491.periodic_shift_invariant_eq_mean (fun θ => h (b, θ))
    (fun θ => hper b θ) hb

end Input2HinvProduct491
