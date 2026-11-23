import Lin321
/-! Job 350: the 149 background and the 149 model operator.
149 accepted scope (review 149 REVIEW.md:23-26): L := the eight-row `physicalLinear` formula with background
`(A = 0, Phi_i = f(y) * standardTriad i)`, `f = r'/r`, `r` = 149's smooth boundary defining function, which is
`KWMW268.rS` (Carriers268.lean:69, "149's smooth boundary defining function (264 D3)"). -/
noncomputable section
namespace KWL0350
open KWTargetPerturbation KWA3OrdinaryParametrix

/-- `f = r'/r` with `r = KWMW268.rS`. -/
def f149 (y : ℝ) : ℝ := deriv KWMW268.rS y / KWMW268.rS y

/-- The 149 background `(A = 0, Phi_i = f(y) * standardTriad i)`. -/
def bg149 : Correction := (0, fun p i => f149 (p 3) • KWA4NahmTau.standardTriad i)

/-- **The 149 model operator** L (the eight rows of `physicalLinear` at the 149 background). -/
abbrev P149 (v : Correction) : KWAlignedAugmentedSource.Output :=
  KWA1Operator.physicalLinear bg149 v

end KWL0350
