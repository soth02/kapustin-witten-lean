import Main685J
import Join506

set_option autoImplicit false
noncomputable section
namespace KWS8Repair699
open KWTargetApproximation KWMinimumTarget
open KWEnergyStepC3H2Model315 KWEnergyStepC3H2Model315.EP45Typed446
open KWEnergyStepC3H2Model315.EP45S1464 KWEnergyStepC3S8Lean297

/-- The 506 EP4F export with the accepted 685 proof in its P7 slot. -/
theorem ep4f_from_685 (d : Data) (A Rs : ℝ) (ha : 0 < d.a)
    (hA : 0 ≤ A) (hRs : 4 * d.a ≤ Rs)
    (hS : ScalarSmooth d) (h1 : S1 d) (hDec : ScalarDecay d A Rs) : EP4F d A Rs :=
  KWNorm506.ep4f_of_P3_r3 d A Rs ha hA hRs hS h1 hDec KWP7Ball685.p7Ball_r1

/-- Exact fixed-radius consumer; P7BallProp is not a residual binder. -/
theorem s8_at_from_685 (d : Data) (R0 C2 A Rs : ℝ) (hMW : MW43 C2)
    (ha : 0 < d.a) (hA : 0 ≤ A) (hRs : 4 * d.a ≤ Rs)
    (hS : ScalarSmooth d) (h1 : S1 d) (hDec : ScalarDecay d A Rs)
    (hR0 : EP6Typed432.r1s A Rs ≤ R0)
    (hEA1 : 4 * C2 * ((53 * A * Rs + 10 * d.a) / R0) ≤ 1) :
    S8Concl d R0 (2 * C2) :=
  KWNorm506.s8_of_P3_r3 d R0 C2 A Rs hMW ha hA hRs hS h1 hDec
    KWP7Ball685.p7Ball_r1 hR0 hEA1

/-- Literal radius in accepted 084 E; C2, A and Rs are chosen before R. -/
noncomputable def endRadius (a C2 A Rs : ℝ) : ℝ :=
  max (EP6Typed432.r1s A Rs) (4 * C2 * (53 * A * Rs + 10 * a))

theorem endRadius_pos (a C2 A Rs : ℝ) (ha : 0 < a) (hRs : 4 * a ≤ Rs) :
    0 < endRadius a C2 A Rs := by
  have hrs : 0 < Rs := lt_of_lt_of_le (by positivity) hRs
  have hf : (0 : ℝ) < max (4 / 3) (8 * A / 3) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact lt_of_lt_of_le (mul_pos hf hrs) (le_max_left _ _)

theorem endRadius_lower (a C2 A Rs : ℝ) :
    EP6Typed432.r1s A Rs ≤ endRadius a C2 A Rs := le_max_left _ _

theorem endRadius_absorbs (a C2 A Rs : ℝ) (ha : 0 < a) (hRs : 4 * a ≤ Rs) :
    4 * C2 * ((53 * A * Rs + 10 * a) / endRadius a C2 A Rs) ≤ 1 := by
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (endRadius_pos a C2 A Rs ha hRs)).2
  simpa only [one_mul] using (le_max_right (EP6Typed432.r1s A Rs)
    (4 * C2 * (53 * A * Rs + 10 * a)))

/-- Guard-free assembly, retaining the actual analytic and scalar premises. -/
theorem s8_exists_unguarded (d : Data) (C2 A Rs : ℝ) (hMW : MW43 C2)
    (ha : 0 < d.a) (hA : 0 ≤ A) (hRs : 4 * d.a ≤ Rs)
    (hS : ScalarSmooth d) (h1 : S1 d) (hDec : ScalarDecay d A Rs) :
    ∃ R0 : ℝ, 0 < R0 ∧ 0 ≤ 2 * C2 ∧
      S8Concl d R0 (2 * C2) ∧ S8Concl d (max R0 (2 * d.a)) (2 * C2) := by
  let R0 := endRadius d.a C2 A Rs
  have h := s8_at_from_685 d R0 C2 A Rs hMW ha hA hRs hS h1 hDec
    (endRadius_lower ..) (endRadius_absorbs d.a C2 A Rs ha hRs)
  exact ⟨R0, endRadius_pos d.a C2 A Rs ha hRs, mul_nonneg (by norm_num) hMW.1,
    h, S8Concl_mono d h (le_max_left _ _)⟩

/-- The guarded S12 consumer: inherited data guards supply ha, smoothness and S1. -/
theorem s8_exists_guarded (d : Data) (hd : ValidData d) (hs : ScalarData d)
    (C2 A Rs : ℝ) (hMW : MW43 C2) (hA : 0 ≤ A) (hRs : 4 * d.a ≤ Rs)
    (hDec : ScalarDecay d A Rs) :
    ∃ R0 : ℝ, 0 < R0 ∧ 0 ≤ 2 * C2 ∧
      S8Concl d R0 (2 * C2) ∧ S8Concl d (max R0 (2 * d.a)) (2 * C2) :=
  s8_exists_unguarded d C2 A Rs hMW hd.1 hA hRs hs.1 hs.2.1 hDec

/-- Full original guarded S8, conditional on the two inherited analytic suppliers.
No new named hypothesis and no existentially adjustable model operator is introduced. -/
theorem s8_of_inherited_suppliers
    (hMW : ∃ C2 : ℝ, MW43 C2)
    (hDec : ∀ d : Data, ValidData d → ScalarData d →
      ∃ A Rs : ℝ, 0 ≤ A ∧ 4 * d.a ≤ Rs ∧ ScalarDecay d A Rs) : S8 := by
  intro d hd hs
  obtain ⟨C2, hm⟩ := hMW
  obtain ⟨A, Rs, hA, hRs, hdec⟩ := hDec d hd hs
  obtain ⟨R0, _, _, h, _⟩ := s8_exists_guarded d hd hs C2 A Rs hm hA hRs hdec
  exact ⟨R0, 2 * C2, h⟩

end KWS8Repair699
