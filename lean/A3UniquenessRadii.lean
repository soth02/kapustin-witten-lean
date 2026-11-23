import A3FieldFaithfulness

/-! Uniform constants for coercive absorption. No inverse or field equation
is asserted by the arithmetic alone. -/
noncomputable section
namespace KWA3UniquenessRadii

def bendRadius (C KD:ℝ) : ℝ := 1/(4*((C+1)*(KD+1)))
def competitorRadius (C KQ:ℝ) : ℝ := 1/(8*((C+1)*(KQ+1)))

theorem radii_positive (C KD KQ:ℝ) (hC:0≤C) (hD:0≤KD) (hQ:0≤KQ) :
    0<bendRadius C KD ∧ 0<competitorRadius C KQ := by
  constructor <;> simp only [bendRadius,competitorRadius] <;> positivity

theorem uniform_absorption (C KD KQ a:ℝ) (hC:0≤C) (hD:0≤KD) (hQ:0≤KQ)
    (ha:0≤a) (hsmall:a≤bendRadius C KD) :
    C*(KD*a+2*KQ*competitorRadius C KQ)≤1/2 := by
  have hdenD:0<4*((C+1)*(KD+1)):=by positivity
  have hdenQ:0<8*((C+1)*(KQ+1)):=by positivity
  have hda:a*(4*((C+1)*(KD+1)))≤1 := (le_div_iff₀ hdenD).mp hsmall
  have hdr:C*KD≤(C+1)*(KD+1):=by nlinarith
  have hdb:=mul_le_mul_of_nonneg_right hdr ha
  have hdc:C*KD*a≤1/4:=by nlinarith
  have hr:0≤competitorRadius C KQ:=
    (radii_positive C KD KQ hC hD hQ).2.le
  have hrmul:competitorRadius C KQ*(8*((C+1)*(KQ+1)))=1 :=
    div_mul_cancel₀ _ hdenQ.ne'
  have hqr:C*KQ≤(C+1)*(KQ+1):=by nlinarith
  have hqb:=mul_le_mul_of_nonneg_right hqr hr
  have hqc:C*KQ*competitorRadius C KQ≤1/8:=by nlinarith
  nlinarith

end KWA3UniquenessRadii
