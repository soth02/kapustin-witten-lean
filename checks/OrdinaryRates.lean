import KWOrdinaryRates

namespace KWOrdinaryRatesConsumer
open KWTargetApproximation KWTargetOrdinaryBound KWTargetPerturbation

/-- Between the two named strands the scalar error is genuinely quadratic. -/
theorem midpoint (y : ℝ) (hy : 0 < y) (hr : y ≤ 4) :
    let d := KWReferenceCurvature.datum
    y^2/64 ≤ ordinaryRemainder d 0 y ∧ ordinaryRemainder d 0 y ≤ y^2/12 := by
  let d := KWReferenceCurvature.datum
  have hd : d.a = 4 := rfl
  have dist : rootDistance d 0=4 := by
    norm_num [rootDistance,planarDistance,center,hd]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have thin : y ≤ rootDistance (KWFixedProfiles.datum d.profile) 0 := by
    change y ≤ rootDistance d 0
    rwa [dist]
  have pos := hy.trans_le thin
  have lo := KWOrdinaryRates.quadratic_lower d.profile 0 y hy thin
  have hi := (KWOrdinaryRates.scalar_barrier d.profile 0 y hy pos).2
  change 1/4*(y/rootDistance d 0)^2 ≤ ordinaryRemainder d 0 y at lo
  change ordinaryRemainder d 0 y ≤ 4/3*(y/rootDistance d 0)^2 at hi
  rw [dist] at lo hi
  constructor <;> linarith

/-- No height-independent cubic upper bound works on a punctured neighborhood
of this ordinary point, even if the constant and radius can be chosen freely. -/
theorem no_cubic : ¬ ∃ (C δ : ℝ), 0 ≤ C ∧ 0 < δ ∧ ∀ y : ℝ, 0 < y → y < δ →
    ordinaryRemainder KWReferenceCurvature.datum 0 y ≤ C*y^3 := by
  rintro ⟨C,δ,hC,hδ,upper⟩
  let y := min (min (δ/2) 1) (1/(128*(C+1)))
  have hy : 0 < y := lt_min (lt_min (half_pos hδ) zero_lt_one) (by positivity)
  have hd : y < δ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have h1 : y ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hyC : y*(128*(C+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hc : C*y < 1/64 := by nlinarith only [hyC,hy]
  have hsmall := mul_lt_mul_of_pos_right hc (sq_pos_of_pos hy)
  have l := (midpoint y hy (by linarith)).1
  have u := upper y hy hd
  linarith only [l,u,hsmall]
end KWOrdinaryRatesConsumer

#print axioms KWOrdinaryRates.scalar_barrier
#print axioms KWOrdinaryRates.quadratic_lower
#print axioms KWOrdinaryRates.thin_jets
#print axioms KWOrdinaryRates.compact_jets
#print axioms KWOrdinaryRatesConsumer.midpoint
#print axioms KWOrdinaryRatesConsumer.no_cubic
