import KerRealPompeiuDisk789

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealPompeiuZeroVariant217
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWTargetApproximation
open MeasureTheory Set

theorem pompeiuZero_of_variant217 (C : ℝ)
    (hT : ∀ (d : Data), 0 < d.a → ∀ (M : ℝ) (weight : SpatialPoint → ℝ),
      WeightBound d.a M weight → ∀ b c K : SpatialPoint → PairValue,
      PairSmooth b → PairSmooth c → PairSmooth K →
      MemLp (heightDivide 1 b) 2 spatialMeasure →
      MemLp (heightDivide 1 c) 2 spatialMeasure →
      MemLp (heightDivide 1 K) 2 spatialMeasure →
      (∀ z ∈ spatialH, pairDerivative b 2 z =
        (Real.sqrt 2 * (weight z)⁻¹) • conjugateProduct d (K z) z) →
      (∀ z ∈ spatialH,
        pairDerivative b 0 z 0 + pairDerivative b 1 z 1 =
          Real.sqrt 2 * (weight z)⁻¹ * (polyP d z * c z 1 - polyQ z * c z 0) ∧
        pairDerivative b 0 z 1 - pairDerivative b 1 z 0 =
          -Real.sqrt 2 * (weight z)⁻¹ * (polyP d z * c z 0 + polyQ z * c z 1)) →
      ∀ s : ℝ, s = 1 ∨ s = -1 →
        ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
          ‖b ![s * d.a, 0, 1]‖ ^ 2 ≤
            (Real.exp (2 * M) / Real.pi) * (∫ q : Fin 2 → ℝ,
              ‖heightDivide 1 c ![q 0, q 1, y]‖ ^ 2) +
            C * (∫ q : Fin 2 → ℝ,
              ‖heightDivide 1 b ![q 0, q 1, y]‖ ^ 2)) :
    KWSequential713.PompeiuZero := by
  intro d ha M weight hw b c K hb hc hK hbL2 hcL2 hKL2 hv hhor
  have hG :=
    ((KerRealStep5RowA7PompeiuZeroDisk789.height_energy_integrable c hcL2).const_mul
      (Real.exp (2 * M) / Real.pi)).add
    ((KerRealStep5RowA7PompeiuZeroDisk789.height_energy_integrable b hbL2).const_mul C)
  have hplus : b ![d.a, 0, 1] = 0 := by
    apply KerRealStep5RowA7PompeiuZeroDisk789.pair_eq_zero_of_integrable_majorant
      (b ![d.a, 0, 1]) _ hG
    simpa only [one_mul] using
      hT d ha M weight hw b c K hb hc hK hbL2 hcL2 hKL2 hv hhor 1 (Or.inl rfl)
  have hminus : b ![-d.a, 0, 1] = 0 := by
    apply KerRealStep5RowA7PompeiuZeroDisk789.pair_eq_zero_of_integrable_majorant
      (b ![-d.a, 0, 1]) _ hG
    simpa only [neg_one_mul] using
      hT d ha M weight hw b c K hb hc hK hbL2 hcL2 hKL2 hv hhor (-1) (Or.inr rfl)
  intro y hy
  obtain ⟨hp, hm⟩ := KerRealStep5RowA7PompeiuZero779.strands_constant
    d weight b K hb hv y 1 hy zero_lt_one
  exact ⟨hp.trans hplus, hm.trans hminus⟩

end KerRealPompeiuZeroVariant217
