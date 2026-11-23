import KerRealEveryFibreInterval1003
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealCompactPrimitiveBound1004
noncomputable abbrev hardy908 := KerRealEveryFibreInterval1003.hardy908
noncomputable abbrev loIntegrand908 := KerRealEveryFibreInterval1003.loIntegrand908

theorem liftHeight_eq1004 (q : Fin 2 → ℝ) (y s : ℝ) :
    liftHeight ![q 0,q 1,y] s = ![q 0,q 1,s] :=
  rfl

theorem psi_eq1004 (d : Data) (f : Field) (q : Fin 2 → ℝ) (y : ℝ) :
    psi d f ![q 0,q 1,y] = ∫ s in (0 : ℝ)..y, loIntegrand908 d f ![q 0,q 1,s] :=
  rfl

theorem psi_zero1004 (d : Data) (f : Field) (q : Fin 2 → ℝ) :
    psi d f ![q 0,q 1,0] = 0 := by
  rw [psi_eq1004, intervalIntegral.integral_same]

theorem integral_sqrt1004 (y : ℝ) :
    (∫ s in (0 : ℝ)..y, Real.sqrt s) = (2/3 : ℝ) * y^(3/2 : ℝ) := by
  have hcongr : (fun s : ℝ => Real.sqrt s) = (fun s : ℝ => s ^ (1 / 2 : ℝ)) := by
    funext s
    exact Real.sqrt_eq_rpow s
  rw [hcongr, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
  have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [h32, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  ring

theorem integral_const_mul_sqrt1004 (A y : ℝ) :
    (∫ s in (0 : ℝ)..y, A * Real.sqrt s) = (2/3 : ℝ) * A * y^(3/2 : ℝ) := by
  rw [intervalIntegral.integral_const_mul, integral_sqrt1004]
  ring

theorem compact_primitive_bound908 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set (Fin 2 → ℝ)) (hK : IsCompact K) (Y : ℝ) (hY : 0 < Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Field),
      ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH →
      Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure →
      (∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) →
      ∀ q ∈ K, ∀ y : ℝ, 0 ≤ y → y ≤ Y →
        ‖psi d f ![q 0,q 1,y]‖ ≤ (2/3 : ℝ) * C * hardy908 f * y^(3/2 : ℝ) := by
  obtain ⟨C, hC, hdom⟩ :=
    KerRealWeightedCompactDomination1002.weighted_compact_domination908 d hs K hK Y hY
  refine ⟨C, hC, ?_⟩
  intro f hf hE hker q hq y hy0 hyY
  rcases eq_or_lt_of_le hy0 with rfl | hy
  · rw [psi_zero1004, norm_zero]
    have hy32 : (0 : ℝ) ^ (3 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)
    rw [hy32, mul_zero]
  · have hI1 : IntervalIntegrable (fun s => loIntegrand908 d f ![q 0,q 1,s]) volume 0 y :=
      KerRealEveryFibreInterval1003.all_fibre_interval908 d hs f hf hE hker q y hy
    have hg : IntervalIntegrable (fun s => C * hardy908 f * Real.sqrt s) volume 0 y :=
      (Real.continuous_sqrt.intervalIntegrable 0 y).const_mul (C * hardy908 f)
    rw [psi_eq1004]
    calc
      ‖∫ s in (0 : ℝ)..y, loIntegrand908 d f ![q 0,q 1,s]‖
        ≤ ∫ s in (0 : ℝ)..y, ‖loIntegrand908 d f ![q 0,q 1,s]‖ :=
          intervalIntegral.norm_integral_le_integral_norm hy.le
      _ = ∫ s in Set.Ioc 0 y, ‖loIntegrand908 d f ![q 0,q 1,s]‖ :=
          intervalIntegral.integral_of_le hy.le
      _ ≤ ∫ s in Set.Ioc 0 y, C * hardy908 f * Real.sqrt s :=
          MeasureTheory.setIntegral_mono_on hI1.1.norm hg.1 measurableSet_Ioc
            (fun s hs => (hdom f hf hE hker q hq s hs.1 (hs.2.trans hyY)).1)
      _ = ∫ s in (0 : ℝ)..y, C * hardy908 f * Real.sqrt s :=
          (intervalIntegral.integral_of_le hy.le).symm
      _ = (2/3 : ℝ) * (C * hardy908 f) * y^(3/2 : ℝ) :=
          integral_const_mul_sqrt1004 (C * hardy908 f) y
      _ = (2/3 : ℝ) * C * hardy908 f * y^(3/2 : ℝ) := by ring
end KerRealCompactPrimitiveBound1004
