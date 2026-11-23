import P4Absorption

noncomputable section
set_option autoImplicit false
namespace KWP8Absorption
open KWP4Absorption

/-- The second gain has twenty times the first gain's absorption coefficient. -/
theorem energy_budget (S κ M T U F E B C B0 V8 V6 : ℝ)
    (hS : 0≤S) (hSob : F^2≤S*E) (hEnergy : E≤12800*(B+C))
    (hB : B≤B0) (hC : C≤3*κ^2*U^2*F^2+3*M^2*V8+3*T^2*V6) :
    F^2≤12800*S*(B0+3*M^2*V8+3*T^2*V6)+(38400*S*κ^2)*U^2*F^2 := by
  have he := mul_le_mul_of_nonneg_left hEnergy hS
  have hb := mul_le_mul_of_nonneg_left (add_le_add hB hC) (by positivity : 0≤12800*S)
  nlinarith [he,hb]

/-- The old first-gain threshold is inadequate for the enlarged coefficient. -/
theorem old_threshold_inadequate : (1/2:ℝ)<20*(criticalThreshold 1)^2 := by
  norm_num [criticalThreshold]

/-- A concrete control for using the new coefficient in the cutoff choice. -/
theorem new_threshold_fixture : 20*(criticalThreshold 20)^2≤(1/2:ℝ) := by
  norm_num [criticalThreshold]

end KWP8Absorption
