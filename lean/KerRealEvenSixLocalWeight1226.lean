import KerRealJoinObjects796
import KerRealStep5RowA6S2Weight776

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealEvenSixLocalWeight1226
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

def LocalWeightBound1224 : Prop :=
  ∀ (d : Data) (hs : KWMinimumTarget.ScalarData d) (K : Set (Fin 2 → ℝ)),
    IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ q ∈ K, ∀ y : ℝ, 0 < y → y ≤ 1 → weight d ![q 0,q 1,y] ≤ C*y

/-- A radius estimate uses no scalar equation and permits height zero. -/
theorem radius_bound (a L : ℝ) (q : Fin 2 → ℝ) (y : ℝ)
    (hL : 0 ≤ L) (hx : |q 0| ≤ L) (hw : |q 1| ≤ L)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    strandRadius a ![q 0,q 1,y] ≤ Real.sqrt ((L+|a|)^2+L^2+1) := by
  have hxa : |q 0-a| ≤ L+|a| := by
    calc
      |q 0-a| ≤ |q 0|+|a| := by simpa using abs_sub_le (q 0) 0 a
      _ ≤ L+|a| := by linarith
  have hxa2 : (q 0-a)^2 ≤ (L+|a|)^2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (q 0-a)) (by positivity : 0 ≤ L+|a|)).2 hxa
  have hw2 : (q 1)^2 ≤ L^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (q 1)) hL).2 hw
  have hy2 : y^2 ≤ (1 : ℝ)^2 := (sq_le_sq₀ hy (by norm_num)).2 hy1
  change Real.sqrt ((q 0-a)^2+(q 1)^2+y^2) ≤ _
  apply Real.sqrt_le_sqrt
  nlinarith

/-- Compact uniformization of the literal supplied two-radius upper bound. -/
theorem compact_weight_bound (d : Data) (M : ℝ)
    (hW : WeightBound d.a M (weight d)) (K : Set (Fin 2 → ℝ))
    (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ q ∈ K, ∀ y : ℝ, 0 < y → y ≤ 1 → weight d ![q 0,q 1,y] ≤ C*y := by
  obtain ⟨L, hL, hLK⟩ := hK.isBounded.exists_pos_norm_le
  let B : ℝ := (L+|d.a|)^2+L^2+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨Real.exp M*B, mul_nonneg (Real.exp_nonneg M) hB, ?_⟩
  intro q hq y hy hy1
  have hx : |q 0| ≤ L := by
    have h0 : |q 0| ≤ ‖q‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm q 0
    exact h0.trans (hLK q hq)
  have hw : |q 1| ≤ L := by
    have h1 : |q 1| ≤ ‖q‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm q 1
    exact h1.trans (hLK q hq)
  have hrp := radius_bound d.a L q y hL.le hx hw hy.le hy1
  have hrm := radius_bound (-d.a) L q y hL.le hx hw hy.le hy1
  simp only [abs_neg] at hrm
  have hprod : strandRadius d.a ![q 0,q 1,y] *
      strandRadius (-d.a) ![q 0,q 1,y] ≤ B := by
    calc
      _ ≤ Real.sqrt B * Real.sqrt B :=
        mul_le_mul hrp hrm (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = B := Real.mul_self_sqrt hB
  have hz : (![q 0,q 1,y] : SpatialPoint) ∈ spatialH := hy
  have hu := (hW.2.2 _ hz).2
  change weight d ![q 0,q 1,y] ≤
    Real.exp M*y*strandRadius d.a ![q 0,q 1,y]*strandRadius (-d.a) ![q 0,q 1,y] at hu
  calc
    weight d ![q 0,q 1,y] ≤ _ := hu
    _ = (Real.exp M*y)*(strandRadius d.a ![q 0,q 1,y]*
        strandRadius (-d.a) ![q 0,q 1,y]) := by ring
    _ ≤ (Real.exp M*y)*B :=
      mul_le_mul_of_nonneg_left hprod (mul_nonneg (Real.exp_nonneg M) hy.le)
    _ = (Real.exp M*B)*y := by ring

/-- Original full ScalarData telescope; only its smoothness and S2 projections are consumed. -/
theorem local_weight_bound1226 : LocalWeightBound1224 := by
  intro d hs K hK
  obtain ⟨M, hM⟩ :=
    (KerRealStep5RowA6S2Weight776.s2Weight : KWSequential713.S2Weight) d hs.1 hs.2.2.1
  exact compact_weight_bound d M hM K hK

end KerRealEvenSixLocalWeight1226
