/-
Packet 108 -- the frozen PRIMARY export (`NZ-E-Lean`).

ASSEMBLY ONLY.  Every mathematical ingredient below is an already accepted
theorem; this module contains no new analysis, no new density identity and no
new positivity argument.  It performs the integer case split

    n != 0   ==>   n >= 1   or   -n >= 1

and routes each case to its accepted supplier:

  * n = 1   -- the accepted exceptional physical sign
              `KWOppositeConsumer083.physical_nonneg_of_mode083`, reached through
              the accepted action seam `KWConsumer084.xi084_one084`
              (`Xi084 1 = Xi066`);
  * n >= 2  -- the accepted high-mode sign
              `KWHighEnergy106.actual_high_mode_energy_nonneg106`;
  * n <= -1 -- the accepted conjugation transport
              `KWIntConj001.sign_transfer001` applied to the positive case at
              `-n >= 1`.

Nothing is assumed about the desired sign, no integrability or density premise is
introduced, and the core predicate, the finite frame angle and the sampling
radius are the ORIGINAL ones throughout.  `PairCore084` is the original global
smooth compact-support core; `Mode084` quantifies over every upper unit direction
(including the pole) and every real angle; `E085` is the unchanged sum of the two
original physical `Q` energies at the same radius.

This is a SIGN statement only.  No strict positivity, no nonzero-field existence,
no zero-mode claim, no all-mode passage, no `CoreEnergyNonneg` and no KW
existence statement is made here.
-/
import HighEnergy106
import OppositeConsumer083
import IntegerConj001
import IntegerConsumer084

set_option autoImplicit false

noncomputable section

namespace KWNonzero108

/-! ## 1.  The exceptional winding `+1` bridge.

The 083 exceptional sign is stated against the ORIGINAL trace law
`KWActual070.ModeOneTrace070`, whose fibre action is `KWPole066.Xi066` (built
from `ExpU066`).  The 084 integer mode law uses `Xi084`, built from the finite
rotation `Uc066`.  They are NOT definitionally identical: the accepted theorem
`KWConsumer084.xi084_one084` supplies the exponential/finite-rotation equality.
-/

/-- **The literal `+1` mode bridge.**  Same pair, same radius, same directions,
same angles; only the accepted action equality is used. -/
theorem modeOne_bridge108 (q : KWInteger084.Pair084) (r : ℝ)
    (hm : KWInteger084.Mode084 1 q r) :
    KWActual070.ModeOneTrace070 q.1 q.2 r := by
  intro w hw hpos θ
  have h := hm w hw hpos θ
  rwa [KWConsumer084.xi084_one084] at h

/-- **The exceptional sign as a `SignAt001` assertion.** -/
theorem sign_one108 (r : ℝ) (hr : 0 < r) : KWIntConj001.SignAt001 1 r hr := by
  intro p hp hmode
  exact KWOppositeConsumer083.physical_nonneg_of_mode083 p.1 p.2 hp.1 hp.2 r hr
    (modeOne_bridge108 p r hmode)

/-! ## 2.  Every positive winding. -/

/-- **The positive-winding sign.**  `m = 1` is the accepted exceptional theorem;
`m >= 2` is the accepted high-mode theorem, applied literally. -/
theorem sign_pos108 (m : ℤ) (hm : 1 ≤ m) (r : ℝ) (hr : 0 < r) :
    KWIntConj001.SignAt001 m r hr := by
  rcases eq_or_lt_of_le hm with h | h
  · rw [← h]
    exact sign_one108 r hr
  · intro p hp hmode
    have h2 : (2 : ℤ) ≤ m := by omega
    exact KWHighEnergy106.actual_high_mode_energy_nonneg106 m p hp r hr h2 hmode

/-! ## 3.  The frozen 108 primary export. -/

/-- **The original physical energy of an actual core pair carrying ANY nonzero
integer winding at a positive physical sampling radius is nonnegative.**

Hypotheses: the original global core `PairCore084`, a positive radius, `n ≠ 0`
and the original all-direction all-angle integer mode law `Mode084 n`.  No
supplied sign, no positive-mode assumption, no transport assertion, no
integrability premise and no altered core predicate occurs. -/
theorem actual_nonzero_mode_energy_nonneg108
    (n : ℤ) (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hn : n ≠ 0)
    (hm : KWInteger084.Mode084 n q r) :
    0 ≤ KWEnergy085.E085 q hq r hr := by
  rcases lt_or_gt_of_ne hn with h | h
  · -- Negative winding: transport the accepted positive sign at `-n ≥ 1`.
    have h1 : (1 : ℤ) ≤ -n := by omega
    have hsign : KWIntConj001.SignAt001 (-(-n)) r hr :=
      (KWIntConj001.sign_transfer001 (-n) r hr).mp (sign_pos108 (-n) h1 r hr)
    rw [neg_neg] at hsign
    exact hsign q hq hm
  · -- Positive winding.
    have h1 : (1 : ℤ) ≤ n := by omega
    exact sign_pos108 n h1 r hr q hq hm

end KWNonzero108

end

#check @KWNonzero108.actual_nonzero_mode_energy_nonneg108
#print axioms KWNonzero108.actual_nonzero_mode_energy_nonneg108
