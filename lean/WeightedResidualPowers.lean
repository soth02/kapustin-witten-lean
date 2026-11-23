import EnergyFunctionals
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Exact integrability thresholds for the specified residual power majorants.
The ordinary majorant uses the ACTUAL height weight, not a substituted weight.
These are one-dimensional majorant criteria, not estimates or integrability
of the actual seven-row source. A divergent majorant does not prove that the
source itself diverges. Physical coordinate/volume comparison remains separate. -/
noncomputable section
namespace KWTargetWeightedResidualPowers
open KWTargetEnergy MeasureTheory Set intervalIntegral

/-- Square of the weighted ordinary transition power y^(beta-2). -/
def ordinarySquared (epsilon beta y : ℝ) : ℝ :=
  ((weight epsilon y)⁻¹ * y^(beta-2))^2

private theorem square_rpow (x a : ℝ) (hx : 0≤x) : (x^a)^2=x^(2*a) := by
  rw [← Real.rpow_natCast (x^a) 2, ← Real.rpow_mul hx]
  congr 1
  ring

/-- The actual normalized height weight introduces a positive continuous
factor; the singular power is exactly 2*beta-4-2*epsilon. -/
theorem ordinary_squared_identity (epsilon beta y : ℝ) (hy : 0<y) :
    ordinarySquared epsilon beta y =
      y^(2*(beta-2)-2*epsilon)*(1+y)^(2*epsilon) := by
  have h1 : 0<1+y := by linarith
  rw [ordinarySquared,mul_pow,weight,Real.div_rpow hy.le h1.le,inv_div,div_pow,
    square_rpow _ _ h1.le,square_rpow _ _ hy.le,square_rpow _ _ hy.le,
    Real.rpow_sub hy]
  ring

private theorem continuous_unit (r H : ℝ) :
    ContinuousOn (fun y:ℝ => (1+y)^r) (Icc 0 H) := by
  apply (continuousOn_const.add continuousOn_id).rpow_const
  intro y hy
  left
  change 1+y≠0
  linarith [hy.1]

private theorem power_times_unit_iff (a r H : ℝ) (hH : 0<H) :
    IntegrableOn (fun y:ℝ => y^a*(1+y)^r) (Ioo 0 H) ↔ -1<a := by
  have hn (y:ℝ) (hy:y∈Icc 0 H) : (1+y)^r≠0 :=
    ne_of_gt (Real.rpow_pos_of_pos (by linarith [hy.1]) _)
  have hsub : Ioo (0:ℝ) H ⊆ Icc 0 H := Ioo_subset_Icc_self
  constructor
  · intro h
    have hm := h.mul_continuousOn_of_subset ((continuous_unit r H).inv₀ hn)
      measurableSet_Ioo isCompact_Icc hsub
    have hp : IntegrableOn (fun y:ℝ => y^a) (Ioo 0 H) :=
      hm.congr_fun (fun y hy => by simp [hn y (hsub hy)]) measurableSet_Ioo
    exact (integrableOn_Ioo_rpow_iff hH).mp hp
  · intro ha
    exact ((integrableOn_Ioo_rpow_iff hH).mpr ha).mul_continuousOn_of_subset
      (continuous_unit r H) measurableSet_Ioo isCompact_Icc hsub

/-- The strict ordinary-boundary threshold, with the original weight. -/
theorem ordinary_integrability_iff (epsilon beta H : ℝ) (hH : 0<H) :
    IntegrableOn (ordinarySquared epsilon beta) (Ioo 0 H) ↔ 3/2+epsilon<beta := by
  have he : EqOn (ordinarySquared epsilon beta)
      (fun y => y^(2*(beta-2)-2*epsilon)*(1+y)^(2*epsilon)) (Ioo 0 H) :=
    fun y hy => ordinary_squared_identity epsilon beta y hy.1
  rw [integrableOn_congr_fun he measurableSet_Ioo,power_times_unit_iff _ _ _ hH]
  constructor <;> intro h <;> linarith

/-- With the written beta=7/4 choice the weight exponent is STRICTLY below 1/4.
The endpoint is excluded for this majorant; no source nonexistence is asserted. -/
theorem seven_quarters_criterion (epsilon H : ℝ) (hH : 0<H) :
    IntegrableOn (ordinarySquared epsilon (7/4)) (Ioo 0 H) ↔ epsilon<1/4 := by
  rw [ordinary_integrability_iff _ _ _ hH]
  constructor <;> intro h <;> linarith

/-- Radial squared majorant for a 1/R source and transverse R^2 volume. -/
theorem knot_radial_criterion (epsilon H : ℝ) (hH : 0<H) :
    IntegrableOn (fun R:ℝ => R^(-2*epsilon)) (Ioo 0 H) ↔ epsilon<1/2 := by
  rw [integrableOn_Ioo_rpow_iff hH]
  constructor <;> intro h <;> linarith

/-- The worse thin-corner angular power after the supplied Fermi cancellation.
This checks only the angular power, not the geometric change of variables. -/
theorem knot_angular_criterion (epsilon beta : ℝ) :
    IntegrableOn (fun sigma:ℝ => sigma^(2*beta-2-2*epsilon)) (Ioo 0 1) ↔
      epsilon<beta-1/2 := by
  rw [integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)]
  constructor <;> intro h <;> linarith

end KWTargetWeightedResidualPowers
