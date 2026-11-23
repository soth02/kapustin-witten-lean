import ScalarEnergySobolev

noncomputable section
set_option autoImplicit false
namespace KWP4Absorption
open MeasureTheory
open scoped ENNReal

def criticalThreshold (A : ℝ) : ℝ := 1/(2*(A+1))

theorem criticalThreshold_pos (A : ℝ) (hA : 0≤A) : 0<criticalThreshold A := by
  unfold criticalThreshold
  positivity

theorem threshold_absorption (A n : ℝ) (hA : 0≤A) (hn : 0≤n)
    (hs : n≤criticalThreshold A) : A*n^2≤1/2 := by
  unfold criticalThreshold at hs
  have hh := (le_div_iff₀ (by positivity : 0<2*(A+1))).mp hs
  have hAn : 0≤A*n := mul_nonneg hA hn
  have hn1 : n≤1 := by nlinarith
  have hc := mul_le_mul_of_nonneg_left hn1 hAn
  nlinarith

theorem energy_budget (S κ M T U F E B C B0 V4 V2 : ℝ)
    (hS : 0≤S) (hSob : F^2≤S*E) (hEnergy : E≤640*(B+C))
    (hB : B≤B0) (hC : C≤3*κ^2*U^2*F^2+3*M^2*V4+3*T^2*V2) :
    F^2≤640*S*(B0+3*M^2*V4+3*T^2*V2)+(1920*S*κ^2)*U^2*F^2 := by
  have he := mul_le_mul_of_nonneg_left hEnergy hS
  have hb := mul_le_mul_of_nonneg_left (add_le_add hB hC) (by positivity : 0≤640*S)
  nlinarith [he,hb]

theorem absorb_energy (A U F D : ℝ) (hA : 0≤A) (hU : 0≤U)
    (hs : U≤criticalThreshold A) (hb : F^2≤D+A*U^2*F^2) :
    F≤1+2*D := by
  have hc := mul_le_mul_of_nonneg_right (threshold_absorption A U hA hU hs) (sq_nonneg F)
  nlinarith [sq_nonneg (F-1/2)]

/-- Finite norms are retained before converting the real absorption estimate
back to an extended norm. This theorem supplies no PDE or energy premise. -/
theorem absorbed_eLpNorm {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    (mu : Measure α) (f : α→F) (hf : MemLp f 4 mu)
    (A U D : ℝ) (hA : 0≤A) (hU : 0≤U)
    (hs : U≤criticalThreshold A)
    (hb : (eLpNorm f 4 mu).toReal^2≤D+A*U^2*(eLpNorm f 4 mu).toReal^2) :
    eLpNorm f 4 mu≤ENNReal.ofReal (1+2*D) := by
  have ht := absorb_energy A U (eLpNorm f 4 mu).toReal D hA hU hs hb
  rw [←ENNReal.ofReal_toReal hf.2.ne]
  exact ENNReal.ofReal_le_ofReal ht

end KWP4Absorption
