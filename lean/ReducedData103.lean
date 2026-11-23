/-
Packet 103 -- frozen parent-owned data module (namespace `KWReduced103`).

These are the frozen 103 plan's literal expressions, nothing else.  They are
NEW NAMES for explicit combinations of the accepted objects; they do not
redefine `p096`, `uMer086`, `vMer086`, `du086`, `dv086`, `rSum101`, `sSum101`,
`mass101`, `potential101`, `margin101` or `I101`.

  derivative103 q r h  = p096 h * (∑ i, (du086 q r h i)^2 + ∑ i, (dv086 q r h i)^2)
  rawPotential103 n q r h = rSum101 q r h
                            + (n:ℝ)^2 / p096 h * mass101 q r h
                            + 2*(n:ℝ) * sSum101 q r h
  reduced103 n q r h   = derivative103 q r h + rawPotential103 n q r h
  square103 q r h      = p096 h * (∑ i, (du086 q r h i - uMer086 q r h i / h)^2
                                   + ∑ i, (dv086 q r h i - vMer086 q r h i / h)^2)

Every sum is literally over `Fin 24`; `/` is ordinary real division; all
integral claims live on `I101 = Set.Ioo 0 1` with Lebesgue `volume`.

`noncomputable` on every real-valued definition (PI check angular-054-claude-02).
-/
import PotentialClosed102
import PiconeTarget007

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWReduced103

open Finset
open KWInteger084
open KWData086
open KWPotentialIntegral101

/-- The unweighted `p096`-weighted Euclidean derivative energy of the ACTUAL
meridian pair, literally over `Fin 24` in each field. -/
noncomputable def derivative103 (q : Pair084) (r h : ℝ) : ℝ :=
  KWPhysK2096.p096 h *
    ((∑ i : Fin 24, (du086 q r h i) ^ 2) + ∑ i : Fin 24, (dv086 q r h i) ^ 2)

/-- The RAW angular potential: the three literal `potential100` pieces with the
mass coefficient `n^2/p` only -- i.e. WITHOUT the extra `+2` of `potential101`. -/
noncomputable def rawPotential103 (n : ℤ) (q : Pair084) (r h : ℝ) : ℝ :=
  rSum101 q r h
    + (n : ℝ) ^ 2 / KWPhysK2096.p096 h * mass101 q r h
    + 2 * (n : ℝ) * sSum101 q r h

/-- The reduced angular density: derivative energy plus RAW potential. -/
noncomputable def reduced103 (n : ℤ) (q : Pair084) (r h : ℝ) : ℝ :=
  derivative103 q r h + rawPotential103 n q r h

/-- The Picone shifted square, in the same unweighted `Fin 24` coordinates. -/
noncomputable def square103 (q : Pair084) (r h : ℝ) : ℝ :=
  KWPhysK2096.p096 h *
    ((∑ i : Fin 24, (du086 q r h i - uMer086 q r h i / h) ^ 2)
      + ∑ i : Fin 24, (dv086 q r h i - vMer086 q r h i / h) ^ 2)

/-- The square is pointwise nonnegative on `I101` (`p096 h = 1 - h^2 ≥ 0`). -/
theorem square_nonneg103 (q : Pair084) (r : ℝ) {h : ℝ} (hh : h ∈ I101) :
    0 ≤ square103 q r h := by
  have hp : 0 ≤ KWPhysK2096.p096 h := le_of_lt (p096_pos101 hh)
  unfold square103
  have h1 : (0:ℝ) ≤ (∑ i : Fin 24, (du086 q r h i - uMer086 q r h i / h) ^ 2)
      + ∑ i : Fin 24, (dv086 q r h i - vMer086 q r h i / h) ^ 2 := by
    have a : (0:ℝ) ≤ ∑ i : Fin 24, (du086 q r h i - uMer086 q r h i / h) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have b : (0:ℝ) ≤ ∑ i : Fin 24, (dv086 q r h i - vMer086 q r h i / h) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  exact mul_nonneg hp h1

end KWReduced103

#check @KWReduced103.derivative103
#check @KWReduced103.rawPotential103
#check @KWReduced103.reduced103
#check @KWReduced103.square103
#check @KWReduced103.square_nonneg103
