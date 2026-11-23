import Cut443
/-! hORD Route A U4a (turn eaafbf51, v785): the R444-a coordinate constants (778 CONTRACT.md:276-282).
`Lcoord785` is transcribed verbatim from HordU3Iface778.lean:37-39 (statement-only module of partial review 778, whose accepted scope
states that raw Lcoord agrees with the cited MW/R444 conventions on y>0). This module does not import HordU3Iface778.
The worker REPLACES the two `sorry` bodies of `MCoord785` / `B1Coord785` by explicit integer matrices transcribed entrywise from the pinned
review_symbol.py (M_of k, B_of 1; flat index 12*s+3*i+c), and defines `M444` / `B1444` from them through the coordinate structure of
KWA1BackgroundInteraction.State (probe it first). The two theorem headers below are fixed. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology ContDiff Matrix
namespace HordR444CoordinateOperator785
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWOneSided419 KWCut443

abbrev State := KWA1BackgroundInteraction.State

/-- Raw coordinate operator of R444-a: Σ_j M_j ∂_j Ψ + y⁻¹ B1 Ψ (444 REVIEW:29-32). -/
def Lcoord785 (M : Fin 4 → State →L[ℝ] State) (B1 : State →L[ℝ] State) (Ψ : Point → State) (p : Point) : State :=
  ∑ j : Fin 4, M j (fderiv ℝ Ψ p (Pi.single j 1)) + (p 3)⁻¹ • B1 (Ψ p)

/-! ## (a)–(b) 24×24 Integer Matrices, Sparse Entry Tables, and Clifford Symbol Identity -/

/-- `M_0`: coefficient of `∂_0` in `KWA1Operator.physicalLinear` (flat order `12*s + 3*i + c`). -/
def M0 : Matrix (Fin 24) (Fin 24) ℤ := !![
   0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0
]

/-- `M_1`: coefficient of `∂_1` in `KWA1Operator.physicalLinear` (flat order `12*s + 3*i + c`). -/
def M1 : Matrix (Fin 24) (Fin 24) ℤ := !![
  -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0
]

/-- `M_2`: coefficient of `∂_2` in `KWA1Operator.physicalLinear` (flat order `12*s + 3*i + c`). -/
def M2 : Matrix (Fin 24) (Fin 24) ℤ := !![
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1;
  -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0;
   0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0
]

/-- `M_3`: coefficient of `∂_3` in `KWA1Operator.physicalLinear` (flat order `12*s + 3*i + c`). -/
def M3 : Matrix (Fin 24) (Fin 24) ℤ := !![
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0;
  -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0
]

/-- R444-a first-order coefficients, integer form (review_symbol.py M_of k). -/
def MCoord785 : Fin 4 → Matrix (Fin 24) (Fin 24) ℤ := ![M0, M1, M2, M3]

/-- R444-a zeroth-order coefficient at y = 1, integer form (review_symbol.py B_of 1). -/
def B1Coord785 : Matrix (Fin 24) (Fin 24) ℤ := !![
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0;
   0,  0,  0,  0,  1,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1;
   0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0, -1,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0;
   0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1;
   1,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0;
   0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0;
   0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0;
   1,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  1,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0, -1,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  1,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0, -1,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  1,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0
]

/-- Unique nonzero column per row of `MCoord785 k`. -/
noncomputable def mCol (k : Fin 4) (i : Fin 24) : Fin 24 :=
  match k.1 with
  | 0 => match i.1 with
    | 0 => (3 : Fin 24)
    | 1 => (4 : Fin 24)
    | 2 => (5 : Fin 24)
    | 3 => (6 : Fin 24)
    | 4 => (7 : Fin 24)
    | 5 => (8 : Fin 24)
    | 6 => (9 : Fin 24)
    | 7 => (10 : Fin 24)
    | 8 => (11 : Fin 24)
    | 9 => (21 : Fin 24)
    | 10 => (22 : Fin 24)
    | 11 => (23 : Fin 24)
    | 12 => (18 : Fin 24)
    | 13 => (19 : Fin 24)
    | 14 => (20 : Fin 24)
    | 15 => (15 : Fin 24)
    | 16 => (16 : Fin 24)
    | 17 => (17 : Fin 24)
    | 18 => (12 : Fin 24)
    | 19 => (13 : Fin 24)
    | 20 => (14 : Fin 24)
    | 21 => (0 : Fin 24)
    | 22 => (1 : Fin 24)
    | _ => (2 : Fin 24)
  | 1 => match i.1 with
    | 0 => (0 : Fin 24)
    | 1 => (1 : Fin 24)
    | 2 => (2 : Fin 24)
    | 3 => (21 : Fin 24)
    | 4 => (22 : Fin 24)
    | 5 => (23 : Fin 24)
    | 6 => (18 : Fin 24)
    | 7 => (19 : Fin 24)
    | 8 => (20 : Fin 24)
    | 9 => (6 : Fin 24)
    | 10 => (7 : Fin 24)
    | 11 => (8 : Fin 24)
    | 12 => (9 : Fin 24)
    | 13 => (10 : Fin 24)
    | 14 => (11 : Fin 24)
    | 15 => (12 : Fin 24)
    | 16 => (13 : Fin 24)
    | 17 => (14 : Fin 24)
    | 18 => (15 : Fin 24)
    | 19 => (16 : Fin 24)
    | 20 => (17 : Fin 24)
    | 21 => (3 : Fin 24)
    | 22 => (4 : Fin 24)
    | _ => (5 : Fin 24)
  | 2 => match i.1 with
    | 0 => (21 : Fin 24)
    | 1 => (22 : Fin 24)
    | 2 => (23 : Fin 24)
    | 3 => (0 : Fin 24)
    | 4 => (1 : Fin 24)
    | 5 => (2 : Fin 24)
    | 6 => (15 : Fin 24)
    | 7 => (16 : Fin 24)
    | 8 => (17 : Fin 24)
    | 9 => (3 : Fin 24)
    | 10 => (4 : Fin 24)
    | 11 => (5 : Fin 24)
    | 12 => (12 : Fin 24)
    | 13 => (13 : Fin 24)
    | 14 => (14 : Fin 24)
    | 15 => (9 : Fin 24)
    | 16 => (10 : Fin 24)
    | 17 => (11 : Fin 24)
    | 18 => (18 : Fin 24)
    | 19 => (19 : Fin 24)
    | 20 => (20 : Fin 24)
    | 21 => (6 : Fin 24)
    | 22 => (7 : Fin 24)
    | _ => (8 : Fin 24)
  | _ => match i.1 with
    | 0 => (18 : Fin 24)
    | 1 => (19 : Fin 24)
    | 2 => (20 : Fin 24)
    | 3 => (15 : Fin 24)
    | 4 => (16 : Fin 24)
    | 5 => (17 : Fin 24)
    | 6 => (0 : Fin 24)
    | 7 => (1 : Fin 24)
    | 8 => (2 : Fin 24)
    | 9 => (12 : Fin 24)
    | 10 => (13 : Fin 24)
    | 11 => (14 : Fin 24)
    | 12 => (3 : Fin 24)
    | 13 => (4 : Fin 24)
    | 14 => (5 : Fin 24)
    | 15 => (6 : Fin 24)
    | 16 => (7 : Fin 24)
    | 17 => (8 : Fin 24)
    | 18 => (21 : Fin 24)
    | 19 => (22 : Fin 24)
    | 20 => (23 : Fin 24)
    | 21 => (9 : Fin 24)
    | 22 => (10 : Fin 24)
    | _ => (11 : Fin 24)

/-- Sign (`±1`) at `mCol k i` of `MCoord785 k`. -/
noncomputable def mSign (k : Fin 4) (i : Fin 24) : ℤ :=
  match k.1 with
  | 0 => match i.1 with
    | 0 => (1 : ℤ)
    | 1 => (1 : ℤ)
    | 2 => (1 : ℤ)
    | 3 => (1 : ℤ)
    | 4 => (1 : ℤ)
    | 5 => (1 : ℤ)
    | 6 => (1 : ℤ)
    | 7 => (1 : ℤ)
    | 8 => (1 : ℤ)
    | 9 => (1 : ℤ)
    | 10 => (1 : ℤ)
    | 11 => (1 : ℤ)
    | 12 => (-1 : ℤ)
    | 13 => (-1 : ℤ)
    | 14 => (-1 : ℤ)
    | 15 => (1 : ℤ)
    | 16 => (1 : ℤ)
    | 17 => (1 : ℤ)
    | 18 => (-1 : ℤ)
    | 19 => (-1 : ℤ)
    | 20 => (-1 : ℤ)
    | 21 => (1 : ℤ)
    | 22 => (1 : ℤ)
    | _ => (1 : ℤ)
  | 1 => match i.1 with
    | 0 => (-1 : ℤ)
    | 1 => (-1 : ℤ)
    | 2 => (-1 : ℤ)
    | 3 => (-1 : ℤ)
    | 4 => (-1 : ℤ)
    | 5 => (-1 : ℤ)
    | 6 => (1 : ℤ)
    | 7 => (1 : ℤ)
    | 8 => (1 : ℤ)
    | 9 => (1 : ℤ)
    | 10 => (1 : ℤ)
    | 11 => (1 : ℤ)
    | 12 => (1 : ℤ)
    | 13 => (1 : ℤ)
    | 14 => (1 : ℤ)
    | 15 => (-1 : ℤ)
    | 16 => (-1 : ℤ)
    | 17 => (-1 : ℤ)
    | 18 => (-1 : ℤ)
    | 19 => (-1 : ℤ)
    | 20 => (-1 : ℤ)
    | 21 => (1 : ℤ)
    | 22 => (1 : ℤ)
    | _ => (1 : ℤ)
  | 2 => match i.1 with
    | 0 => (1 : ℤ)
    | 1 => (1 : ℤ)
    | 2 => (1 : ℤ)
    | 3 => (-1 : ℤ)
    | 4 => (-1 : ℤ)
    | 5 => (-1 : ℤ)
    | 6 => (-1 : ℤ)
    | 7 => (-1 : ℤ)
    | 8 => (-1 : ℤ)
    | 9 => (-1 : ℤ)
    | 10 => (-1 : ℤ)
    | 11 => (-1 : ℤ)
    | 12 => (1 : ℤ)
    | 13 => (1 : ℤ)
    | 14 => (1 : ℤ)
    | 15 => (1 : ℤ)
    | 16 => (1 : ℤ)
    | 17 => (1 : ℤ)
    | 18 => (-1 : ℤ)
    | 19 => (-1 : ℤ)
    | 20 => (-1 : ℤ)
    | 21 => (1 : ℤ)
    | 22 => (1 : ℤ)
    | _ => (1 : ℤ)
  | _ => match i.1 with
    | 0 => (-1 : ℤ)
    | 1 => (-1 : ℤ)
    | 2 => (-1 : ℤ)
    | 3 => (1 : ℤ)
    | 4 => (1 : ℤ)
    | 5 => (1 : ℤ)
    | 6 => (-1 : ℤ)
    | 7 => (-1 : ℤ)
    | 8 => (-1 : ℤ)
    | 9 => (-1 : ℤ)
    | 10 => (-1 : ℤ)
    | 11 => (-1 : ℤ)
    | 12 => (-1 : ℤ)
    | 13 => (-1 : ℤ)
    | 14 => (-1 : ℤ)
    | 15 => (-1 : ℤ)
    | 16 => (-1 : ℤ)
    | 17 => (-1 : ℤ)
    | 18 => (-1 : ℤ)
    | 19 => (-1 : ℤ)
    | 20 => (-1 : ℤ)
    | 21 => (1 : ℤ)
    | 22 => (1 : ℤ)
    | _ => (1 : ℤ)

/-- Unique nonzero row per column of `MCoord785 k`. -/
noncomputable def mRow (k : Fin 4) (i : Fin 24) : Fin 24 :=
  match k.1 with
  | 0 => match i.1 with
    | 0 => (21 : Fin 24)
    | 1 => (22 : Fin 24)
    | 2 => (23 : Fin 24)
    | 3 => (0 : Fin 24)
    | 4 => (1 : Fin 24)
    | 5 => (2 : Fin 24)
    | 6 => (3 : Fin 24)
    | 7 => (4 : Fin 24)
    | 8 => (5 : Fin 24)
    | 9 => (6 : Fin 24)
    | 10 => (7 : Fin 24)
    | 11 => (8 : Fin 24)
    | 12 => (18 : Fin 24)
    | 13 => (19 : Fin 24)
    | 14 => (20 : Fin 24)
    | 15 => (15 : Fin 24)
    | 16 => (16 : Fin 24)
    | 17 => (17 : Fin 24)
    | 18 => (12 : Fin 24)
    | 19 => (13 : Fin 24)
    | 20 => (14 : Fin 24)
    | 21 => (9 : Fin 24)
    | 22 => (10 : Fin 24)
    | _ => (11 : Fin 24)
  | 1 => match i.1 with
    | 0 => (0 : Fin 24)
    | 1 => (1 : Fin 24)
    | 2 => (2 : Fin 24)
    | 3 => (21 : Fin 24)
    | 4 => (22 : Fin 24)
    | 5 => (23 : Fin 24)
    | 6 => (9 : Fin 24)
    | 7 => (10 : Fin 24)
    | 8 => (11 : Fin 24)
    | 9 => (12 : Fin 24)
    | 10 => (13 : Fin 24)
    | 11 => (14 : Fin 24)
    | 12 => (15 : Fin 24)
    | 13 => (16 : Fin 24)
    | 14 => (17 : Fin 24)
    | 15 => (18 : Fin 24)
    | 16 => (19 : Fin 24)
    | 17 => (20 : Fin 24)
    | 18 => (6 : Fin 24)
    | 19 => (7 : Fin 24)
    | 20 => (8 : Fin 24)
    | 21 => (3 : Fin 24)
    | 22 => (4 : Fin 24)
    | _ => (5 : Fin 24)
  | 2 => match i.1 with
    | 0 => (3 : Fin 24)
    | 1 => (4 : Fin 24)
    | 2 => (5 : Fin 24)
    | 3 => (9 : Fin 24)
    | 4 => (10 : Fin 24)
    | 5 => (11 : Fin 24)
    | 6 => (21 : Fin 24)
    | 7 => (22 : Fin 24)
    | 8 => (23 : Fin 24)
    | 9 => (15 : Fin 24)
    | 10 => (16 : Fin 24)
    | 11 => (17 : Fin 24)
    | 12 => (12 : Fin 24)
    | 13 => (13 : Fin 24)
    | 14 => (14 : Fin 24)
    | 15 => (6 : Fin 24)
    | 16 => (7 : Fin 24)
    | 17 => (8 : Fin 24)
    | 18 => (18 : Fin 24)
    | 19 => (19 : Fin 24)
    | 20 => (20 : Fin 24)
    | 21 => (0 : Fin 24)
    | 22 => (1 : Fin 24)
    | _ => (2 : Fin 24)
  | _ => match i.1 with
    | 0 => (6 : Fin 24)
    | 1 => (7 : Fin 24)
    | 2 => (8 : Fin 24)
    | 3 => (12 : Fin 24)
    | 4 => (13 : Fin 24)
    | 5 => (14 : Fin 24)
    | 6 => (15 : Fin 24)
    | 7 => (16 : Fin 24)
    | 8 => (17 : Fin 24)
    | 9 => (21 : Fin 24)
    | 10 => (22 : Fin 24)
    | 11 => (23 : Fin 24)
    | 12 => (9 : Fin 24)
    | 13 => (10 : Fin 24)
    | 14 => (11 : Fin 24)
    | 15 => (3 : Fin 24)
    | 16 => (4 : Fin 24)
    | 17 => (5 : Fin 24)
    | 18 => (0 : Fin 24)
    | 19 => (1 : Fin 24)
    | 20 => (2 : Fin 24)
    | 21 => (18 : Fin 24)
    | 22 => (19 : Fin 24)
    | _ => (20 : Fin 24)

/-- Sign (`±1`) at `mRow k j` of column `j` of `MCoord785 k`. -/
noncomputable def mRowSign (k : Fin 4) (i : Fin 24) : ℤ :=
  match k.1 with
  | 0 => match i.1 with
    | 0 => (1 : ℤ)
    | 1 => (1 : ℤ)
    | 2 => (1 : ℤ)
    | 3 => (1 : ℤ)
    | 4 => (1 : ℤ)
    | 5 => (1 : ℤ)
    | 6 => (1 : ℤ)
    | 7 => (1 : ℤ)
    | 8 => (1 : ℤ)
    | 9 => (1 : ℤ)
    | 10 => (1 : ℤ)
    | 11 => (1 : ℤ)
    | 12 => (-1 : ℤ)
    | 13 => (-1 : ℤ)
    | 14 => (-1 : ℤ)
    | 15 => (1 : ℤ)
    | 16 => (1 : ℤ)
    | 17 => (1 : ℤ)
    | 18 => (-1 : ℤ)
    | 19 => (-1 : ℤ)
    | 20 => (-1 : ℤ)
    | 21 => (1 : ℤ)
    | 22 => (1 : ℤ)
    | _ => (1 : ℤ)
  | 1 => match i.1 with
    | 0 => (-1 : ℤ)
    | 1 => (-1 : ℤ)
    | 2 => (-1 : ℤ)
    | 3 => (1 : ℤ)
    | 4 => (1 : ℤ)
    | 5 => (1 : ℤ)
    | 6 => (1 : ℤ)
    | 7 => (1 : ℤ)
    | 8 => (1 : ℤ)
    | 9 => (1 : ℤ)
    | 10 => (1 : ℤ)
    | 11 => (1 : ℤ)
    | 12 => (-1 : ℤ)
    | 13 => (-1 : ℤ)
    | 14 => (-1 : ℤ)
    | 15 => (-1 : ℤ)
    | 16 => (-1 : ℤ)
    | 17 => (-1 : ℤ)
    | 18 => (1 : ℤ)
    | 19 => (1 : ℤ)
    | 20 => (1 : ℤ)
    | 21 => (-1 : ℤ)
    | 22 => (-1 : ℤ)
    | _ => (-1 : ℤ)
  | 2 => match i.1 with
    | 0 => (-1 : ℤ)
    | 1 => (-1 : ℤ)
    | 2 => (-1 : ℤ)
    | 3 => (-1 : ℤ)
    | 4 => (-1 : ℤ)
    | 5 => (-1 : ℤ)
    | 6 => (1 : ℤ)
    | 7 => (1 : ℤ)
    | 8 => (1 : ℤ)
    | 9 => (1 : ℤ)
    | 10 => (1 : ℤ)
    | 11 => (1 : ℤ)
    | 12 => (1 : ℤ)
    | 13 => (1 : ℤ)
    | 14 => (1 : ℤ)
    | 15 => (-1 : ℤ)
    | 16 => (-1 : ℤ)
    | 17 => (-1 : ℤ)
    | 18 => (-1 : ℤ)
    | 19 => (-1 : ℤ)
    | 20 => (-1 : ℤ)
    | 21 => (1 : ℤ)
    | 22 => (1 : ℤ)
    | _ => (1 : ℤ)
  | _ => match i.1 with
    | 0 => (-1 : ℤ)
    | 1 => (-1 : ℤ)
    | 2 => (-1 : ℤ)
    | 3 => (-1 : ℤ)
    | 4 => (-1 : ℤ)
    | 5 => (-1 : ℤ)
    | 6 => (-1 : ℤ)
    | 7 => (-1 : ℤ)
    | 8 => (-1 : ℤ)
    | 9 => (1 : ℤ)
    | 10 => (1 : ℤ)
    | 11 => (1 : ℤ)
    | 12 => (-1 : ℤ)
    | 13 => (-1 : ℤ)
    | 14 => (-1 : ℤ)
    | 15 => (1 : ℤ)
    | 16 => (1 : ℤ)
    | 17 => (1 : ℤ)
    | 18 => (-1 : ℤ)
    | 19 => (-1 : ℤ)
    | 20 => (-1 : ℤ)
    | 21 => (-1 : ℤ)
    | 22 => (-1 : ℤ)
    | _ => (-1 : ℤ)

/-- First nonzero column per row of `B1Coord785`. -/
noncomputable def bCol1 (i : Fin 24) : Fin 24 :=
  match i.1 with
  | 0 => (10 : Fin 24)
  | 1 => (9 : Fin 24)
  | 2 => (12 : Fin 24)
  | 3 => (11 : Fin 24)
  | 4 => (12 : Fin 24)
  | 5 => (9 : Fin 24)
  | 6 => (4 : Fin 24)
  | 7 => (3 : Fin 24)
  | 8 => (6 : Fin 24)
  | 9 => (16 : Fin 24)
  | 10 => (11 : Fin 24)
  | 11 => (10 : Fin 24)
  | 12 => (1 : Fin 24)
  | 13 => (0 : Fin 24)
  | 14 => (7 : Fin 24)
  | 15 => (2 : Fin 24)
  | 16 => (5 : Fin 24)
  | 17 => (0 : Fin 24)
  | 18 => (5 : Fin 24)
  | 19 => (2 : Fin 24)
  | 20 => (1 : Fin 24)
  | 21 => (17 : Fin 24)
  | 22 => (14 : Fin 24)
  | _ => (13 : Fin 24)

/-- Sign at `bCol1 i` of `B1Coord785`. -/
noncomputable def bSign1 (i : Fin 24) : ℤ :=
  match i.1 with
  | 0 => (-1 : ℤ)
  | 1 => (1 : ℤ)
  | 2 => (-1 : ℤ)
  | 3 => (-1 : ℤ)
  | 4 => (1 : ℤ)
  | 5 => (1 : ℤ)
  | 6 => (1 : ℤ)
  | 7 => (-1 : ℤ)
  | 8 => (-1 : ℤ)
  | 9 => (-1 : ℤ)
  | 10 => (-1 : ℤ)
  | 11 => (1 : ℤ)
  | 12 => (-1 : ℤ)
  | 13 => (1 : ℤ)
  | 14 => (-1 : ℤ)
  | 15 => (-1 : ℤ)
  | 16 => (-1 : ℤ)
  | 17 => (1 : ℤ)
  | 18 => (1 : ℤ)
  | 19 => (-1 : ℤ)
  | 20 => (1 : ℤ)
  | 21 => (1 : ℤ)
  | 22 => (-1 : ℤ)
  | _ => (1 : ℤ)

/-- Second nonzero column per row of `B1Coord785`. -/
noncomputable def bCol2 (i : Fin 24) : Fin 24 :=
  match i.1 with
  | 0 => (14 : Fin 24)
  | 1 => (17 : Fin 24)
  | 2 => (16 : Fin 24)
  | 3 => (13 : Fin 24)
  | 4 => (20 : Fin 24)
  | 5 => (19 : Fin 24)
  | 6 => (8 : Fin 24)
  | 7 => (23 : Fin 24)
  | 8 => (22 : Fin 24)
  | 9 => (20 : Fin 24)
  | 10 => (15 : Fin 24)
  | 11 => (18 : Fin 24)
  | 12 => (23 : Fin 24)
  | 13 => (8 : Fin 24)
  | 14 => (21 : Fin 24)
  | 15 => (22 : Fin 24)
  | 16 => (21 : Fin 24)
  | 17 => (4 : Fin 24)
  | 18 => (7 : Fin 24)
  | 19 => (6 : Fin 24)
  | 20 => (3 : Fin 24)
  | 21 => (19 : Fin 24)
  | 22 => (18 : Fin 24)
  | _ => (15 : Fin 24)

/-- Sign at `bCol2 i` of `B1Coord785`. -/
noncomputable def bSign2 (i : Fin 24) : ℤ :=
  match i.1 with
  | 0 => (1 : ℤ)
  | 1 => (1 : ℤ)
  | 2 => (-1 : ℤ)
  | 3 => (-1 : ℤ)
  | 4 => (1 : ℤ)
  | 5 => (-1 : ℤ)
  | 6 => (1 : ℤ)
  | 7 => (1 : ℤ)
  | 8 => (-1 : ℤ)
  | 9 => (-1 : ℤ)
  | 10 => (1 : ℤ)
  | 11 => (1 : ℤ)
  | 12 => (-1 : ℤ)
  | 13 => (1 : ℤ)
  | 14 => (1 : ℤ)
  | 15 => (1 : ℤ)
  | 16 => (-1 : ℤ)
  | 17 => (1 : ℤ)
  | 18 => (-1 : ℤ)
  | 19 => (1 : ℤ)
  | 20 => (-1 : ℤ)
  | 21 => (-1 : ℤ)
  | 22 => (1 : ℤ)
  | _ => (-1 : ℤ)

set_option maxRecDepth 100000 in
theorem MCoord785_entry (k : Fin 4) (i j : Fin 24) :
    MCoord785 k i j = if j = mCol k i then mSign k i else 0 := by
  fin_cases k <;> revert i j <;> decide +kernel

set_option maxRecDepth 100000 in
theorem MCoord785_row_entry (k : Fin 4) (i j : Fin 24) :
    MCoord785 k i j = if i = mRow k j then mRowSign k j else 0 := by
  rw [MCoord785_entry]
  revert k i j
  decide +kernel

set_option maxRecDepth 100000 in
theorem B1Coord785_entry (i j : Fin 24) :
    B1Coord785 i j =
      (if j = bCol1 i then bSign1 i else 0) +
      (if j = bCol2 i then bSign2 i else 0) := by
  revert i j; decide +kernel

theorem transpose_mul_MCoord785 (k l : Fin 4) (i j : Fin 24) :
    ((MCoord785 k)ᵀ * MCoord785 l) i j =
      mRowSign k i * MCoord785 l (mRow k i) j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have h (r : Fin 24) :
      MCoord785 k r i * MCoord785 l r j =
        if r = mRow k i then mRowSign k i * MCoord785 l r j else 0 := by
    rw [MCoord785_row_entry k r i]
    split_ifs <;> simp
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

set_option maxRecDepth 100000 in
/-- (i) The 16 Clifford identities (444 REVIEW R444-a), by a kernel-checked computation on the integer matrices. -/
theorem clifford444 (k l : Fin 4) :
    (MCoord785 k)ᵀ * MCoord785 l + (MCoord785 l)ᵀ * MCoord785 k = if k = l then (2 : Matrix (Fin 24) (Fin 24) ℤ) else 0 := by
  ext i j
  simp only [Matrix.add_apply, transpose_mul_MCoord785, MCoord785_entry]
  revert k l i j
  decide +kernel

/-! ## (c)–(d) Coordinate Equivalence, Continuous Linear Maps `M444`, `B1444`, and `coord444_matches` -/

/-- Flatten `State = Fields × Fields` to `Fin 24 → ℝ` via `12*s + 3*i + c` (pure pattern-match form). -/
noncomputable def flatFun (x : State) (idx : Fin 24) : ℝ :=
  match idx.1 with
  | 0 => x.1 0 0 | 1 => x.1 0 1 | 2 => x.1 0 2
  | 3 => x.1 1 0 | 4 => x.1 1 1 | 5 => x.1 1 2
  | 6 => x.1 2 0 | 7 => x.1 2 1 | 8 => x.1 2 2
  | 9 => x.1 3 0 | 10 => x.1 3 1 | 11 => x.1 3 2
  | 12 => x.2 0 0 | 13 => x.2 0 1 | 14 => x.2 0 2
  | 15 => x.2 1 0 | 16 => x.2 1 1 | 17 => x.2 1 2
  | 18 => x.2 2 0 | 19 => x.2 2 1 | 20 => x.2 2 2
  | 21 => x.2 3 0 | 22 => x.2 3 1 | _ => x.2 3 2

/-- First component of `unflatFun`. -/
noncomputable def unflatFunA (v : Fin 24 → ℝ) (i : Fin 4) (c : Fin 3) : ℝ :=
  match i.1, c.1 with
  | 0, 0 => v 0 | 0, 1 => v 1 | 0, _ => v 2
  | 1, 0 => v 3 | 1, 1 => v 4 | 1, _ => v 5
  | 2, 0 => v 6 | 2, 1 => v 7 | 2, _ => v 8
  | _, 0 => v 9 | _, 1 => v 10 | _, _ => v 11

/-- Second component of `unflatFun`. -/
noncomputable def unflatFunB (v : Fin 24 → ℝ) (i : Fin 4) (c : Fin 3) : ℝ :=
  match i.1, c.1 with
  | 0, 0 => v 12 | 0, 1 => v 13 | 0, _ => v 14
  | 1, 0 => v 15 | 1, 1 => v 16 | 1, _ => v 17
  | 2, 0 => v 18 | 2, 1 => v 19 | 2, _ => v 20
  | _, 0 => v 21 | _, 1 => v 22 | _, _ => v 23

/-- Unflatten `Fin 24 → ℝ` to `State = Fields × Fields` (pure pattern-match form). -/
noncomputable def unflatFun (v : Fin 24 → ℝ) : State :=
  (unflatFunA v, unflatFunB v)

/-- Explicit ℝ-linear equivalence `State ≃ₗ[ℝ] (Fin 24 → ℝ)`. -/
noncomputable def toCoord : State ≃ₗ[ℝ] (Fin 24 → ℝ) where
  toFun := flatFun
  invFun := unflatFun
  map_add' x y := by
    funext idx; fin_cases idx <;> rfl
  map_smul' r x := by
    funext idx; fin_cases idx <;> rfl
  left_inv x := by
    rcases x with ⟨a, b⟩
    refine Prod.ext ?_ ?_ <;> funext i c <;> fin_cases i <;> fin_cases c <;> rfl
  right_inv v := by
    funext idx; fin_cases idx <;> rfl

/-- Inverse coordinate equivalence `(Fin 24 → ℝ) ≃ₗ[ℝ] State`. -/
noncomputable def ofCoord : (Fin 24 → ℝ) ≃ₗ[ℝ] State :=
  toCoord.symm

/-- Linear map underlying `M444 k`. -/
noncomputable def M444Lin (k : Fin 4) : State →ₗ[ℝ] State :=
  ofCoord.toLinearMap.comp
    ((Matrix.mulVecLin ((MCoord785 k).map Int.cast)).comp toCoord.toLinearMap)

/-- Linear map underlying `B1444`. -/
noncomputable def B1444Lin : State →ₗ[ℝ] State :=
  ofCoord.toLinearMap.comp
    ((Matrix.mulVecLin (B1Coord785.map Int.cast)).comp toCoord.toLinearMap)

/-- The constants as continuous linear maps on State (through State's coordinates; worker-defined, no `Classical.choose`). -/
def M444 : Fin 4 → State →L[ℝ] State :=
  fun k => LinearMap.toContinuousLinearMap (M444Lin k)

def B1444 : State →L[ℝ] State :=
  LinearMap.toContinuousLinearMap B1444Lin

/-- (d) Exact coordinate identity tying `M444` and `B1444` to `MCoord785` and `B1Coord785` via `ofCoord`. -/
theorem coord444_matches (k : Fin 4) (v : Fin 24 → ℝ) :
    M444 k (ofCoord v) = ofCoord ((MCoord785 k).map Int.cast *ᵥ v) ∧
    B1444 (ofCoord v) = ofCoord (B1Coord785.map Int.cast *ᵥ v) := by
  simp [M444, B1444, M444Lin, B1444Lin, ofCoord, Matrix.mulVecLin_apply]

/-! ## Fast Matrix-Vector Evaluation and 8-Row × 3-Component `Pstd` Equivalence -/

theorem mulVec_MCoord785 (k : Fin 4) (v : Fin 24 → ℝ) (i : Fin 24) :
    ((MCoord785 k).map Int.cast *ᵥ v) i = (mSign k i : ℝ) * v (mCol k i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, MCoord785_entry]
  have h (j : Fin 24) :
      ((if j = mCol k i then mSign k i else 0 : ℤ) : ℝ) * v j =
        if j = mCol k i then (mSign k i : ℝ) * v j else 0 := by
    split_ifs <;> simp
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem mulVec_B1Coord785 (v : Fin 24 → ℝ) (i : Fin 24) :
    (B1Coord785.map Int.cast *ᵥ v) i =
      (bSign1 i : ℝ) * v (bCol1 i) + (bSign2 i : ℝ) * v (bCol2 i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, B1Coord785_entry, Int.cast_add, add_mul,
    Finset.sum_add_distrib]
  have h1 (j : Fin 24) :
      ((if j = bCol1 i then bSign1 i else 0 : ℤ) : ℝ) * v j =
        if j = bCol1 i then (bSign1 i : ℝ) * v j else 0 := by
    split_ifs <;> simp
  have h2 (j : Fin 24) :
      ((if j = bCol2 i then bSign2 i else 0 : ℤ) : ℝ) * v j =
        if j = bCol2 i then (bSign2 i : ℝ) * v j else 0 := by
    split_ifs <;> simp
  simp_rw [h1, h2, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem toCoord_M444 (k : Fin 4) (x : State) (i : Fin 24) :
    toCoord (M444 k x) i = (mSign k i : ℝ) * toCoord x (mCol k i) := by
  change toCoord (ofCoord ((MCoord785 k).map Int.cast *ᵥ toCoord x)) i = _
  rw [ofCoord, LinearEquiv.apply_symm_apply, mulVec_MCoord785]

theorem toCoord_B1444 (x : State) (i : Fin 24) :
    toCoord (B1444 x) i =
      (bSign1 i : ℝ) * toCoord x (bCol1 i) + (bSign2 i : ℝ) * toCoord x (bCol2 i) := by
  change toCoord (ofCoord (B1Coord785.map Int.cast *ᵥ toCoord x)) i = _
  rw [ofCoord, LinearEquiv.apply_symm_apply, mulVec_B1Coord785]

theorem toCoord_apply (x : State) (idx : Fin 24) :
    toCoord x idx = flatFun x idx := rfl

/-- Flat index `3 * r + c` for row `r : Fin 8` and component `c : Fin 3`. -/
noncomputable def rowIdx (r : Fin 8) (c : Fin 3) : Fin 24 :=
  match r.1, c.1 with
  | 0, 0 => 0 | 0, 1 => 1 | 0, _ => 2
  | 1, 0 => 3 | 1, 1 => 4 | 1, _ => 5
  | 2, 0 => 6 | 2, 1 => 7 | 2, _ => 8
  | 3, 0 => 9 | 3, 1 => 10 | 3, _ => 11
  | 4, 0 => 12 | 4, 1 => 13 | 4, _ => 14
  | 5, 0 => 15 | 5, 1 => 16 | 5, _ => 17
  | 6, 0 => 18 | 6, 1 => 19 | 6, _ => 20
  | _, 0 => 21 | _, 1 => 22 | _, _ => 23

/-- Row `idx / 3 : Fin 8` of flat index `idx : Fin 24`. -/
noncomputable def idxRow (idx : Fin 24) : Fin 8 :=
  match idx.1 with
  | 0 | 1 | 2 => 0
  | 3 | 4 | 5 => 1
  | 6 | 7 | 8 => 2
  | 9 | 10 | 11 => 3
  | 12 | 13 | 14 => 4
  | 15 | 16 | 17 => 5
  | 18 | 19 | 20 => 6
  | _ => 7

/-- Component `idx % 3 : Fin 3` of flat index `idx : Fin 24`. -/
noncomputable def idxCol (idx : Fin 24) : Fin 3 :=
  match idx.1 with
  | 0 | 3 | 6 | 9 | 12 | 15 | 18 | 21 => 0
  | 1 | 4 | 7 | 10 | 13 | 16 | 19 | 22 => 1
  | _ => 2

theorem rowIdx_idxRow_idxCol (idx : Fin 24) :
    rowIdx (idxRow idx) (idxCol idx) = idx := by
  fin_cases idx <;> rfl

theorem physicalLinear_row0 (v : KWTargetPerturbation.Correction)
    (p : KWTargetPerturbation.Point) (c : Fin 3) :
    KWL0321.Pstd v p 0 c =
      toCoord
        ((∑ k : Fin 4,
            M444 k (KWStaticKWReconstruction.derivatives v.1 p k,
                    KWStaticKWReconstruction.derivatives v.2 p k)) +
          (p 3)⁻¹ • B1444 (v.1 p, v.2 p))
        (rowIdx 0 c) := by
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, toCoord_M444, toCoord_B1444, Fin.sum_univ_four]
  change KWOperatorConjugation.linearQ (KWA4NahmPhysicalConnection.standardReference.1 p) (KWA4NahmPhysicalConnection.standardReference.2 p) (v.1 p) (v.2 p) (KWStaticKWReconstruction.derivatives v.1 p) (KWStaticKWReconstruction.derivatives v.2 p) 0 1 c = _
  fin_cases c <;>
    dsimp only [rowIdx, mSign, mCol, bSign1, bCol1, bSign2, bCol2, toCoord_apply, flatFun] <;>
    simp [KWA4NahmPhysicalConnection.standardReference, KWA4NahmTau.standardTriad,
      KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
      KWOperatorConjugation.linearB, KWOperatorConjugation.linearG,
      KWOperatorConjugation.gaugeS, KWOperatorConjugation.cov,
      KWStaticKWAlgebra.hodge, KWStaticKWAlgebra.bracket,
      Matrix.vecHead, Matrix.vecTail] <;>
    ring

theorem physicalLinear_row1 (v : KWTargetPerturbation.Correction)
    (p : KWTargetPerturbation.Point) (c : Fin 3) :
    KWL0321.Pstd v p 1 c =
      toCoord
        ((∑ k : Fin 4,
            M444 k (KWStaticKWReconstruction.derivatives v.1 p k,
                    KWStaticKWReconstruction.derivatives v.2 p k)) +
          (p 3)⁻¹ • B1444 (v.1 p, v.2 p))
        (rowIdx 1 c) := by
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, toCoord_M444, toCoord_B1444, Fin.sum_univ_four]
  change KWOperatorConjugation.linearQ (KWA4NahmPhysicalConnection.standardReference.1 p) (KWA4NahmPhysicalConnection.standardReference.2 p) (v.1 p) (v.2 p) (KWStaticKWReconstruction.derivatives v.1 p) (KWStaticKWReconstruction.derivatives v.2 p) 0 2 c = _
  fin_cases c <;>
    dsimp only [rowIdx, mSign, mCol, bSign1, bCol1, bSign2, bCol2, toCoord_apply, flatFun] <;>
    simp [KWA4NahmPhysicalConnection.standardReference, KWA4NahmTau.standardTriad,
      KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
      KWOperatorConjugation.linearB, KWOperatorConjugation.linearG,
      KWOperatorConjugation.gaugeS, KWOperatorConjugation.cov,
      KWStaticKWAlgebra.hodge, KWStaticKWAlgebra.bracket,
      Matrix.vecHead, Matrix.vecTail] <;>
    ring

theorem physicalLinear_row2 (v : KWTargetPerturbation.Correction)
    (p : KWTargetPerturbation.Point) (c : Fin 3) :
    KWL0321.Pstd v p 2 c =
      toCoord
        ((∑ k : Fin 4,
            M444 k (KWStaticKWReconstruction.derivatives v.1 p k,
                    KWStaticKWReconstruction.derivatives v.2 p k)) +
          (p 3)⁻¹ • B1444 (v.1 p, v.2 p))
        (rowIdx 2 c) := by
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, toCoord_M444, toCoord_B1444, Fin.sum_univ_four]
  change KWOperatorConjugation.linearQ (KWA4NahmPhysicalConnection.standardReference.1 p) (KWA4NahmPhysicalConnection.standardReference.2 p) (v.1 p) (v.2 p) (KWStaticKWReconstruction.derivatives v.1 p) (KWStaticKWReconstruction.derivatives v.2 p) 0 3 c = _
  fin_cases c <;>
    dsimp only [rowIdx, mSign, mCol, bSign1, bCol1, bSign2, bCol2, toCoord_apply, flatFun] <;>
    simp [KWA4NahmPhysicalConnection.standardReference, KWA4NahmTau.standardTriad,
      KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
      KWOperatorConjugation.linearB, KWOperatorConjugation.linearG,
      KWOperatorConjugation.gaugeS, KWOperatorConjugation.cov,
      KWStaticKWAlgebra.hodge, KWStaticKWAlgebra.bracket,
      Matrix.vecHead, Matrix.vecTail] <;>
    ring

theorem physicalLinear_row3 (v : KWTargetPerturbation.Correction)
    (p : KWTargetPerturbation.Point) (c : Fin 3) :
    KWL0321.Pstd v p 3 c =
      toCoord
        ((∑ k : Fin 4,
            M444 k (KWStaticKWReconstruction.derivatives v.1 p k,
                    KWStaticKWReconstruction.derivatives v.2 p k)) +
          (p 3)⁻¹ • B1444 (v.1 p, v.2 p))
        (rowIdx 3 c) := by
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, toCoord_M444, toCoord_B1444, Fin.sum_univ_four]
  change KWOperatorConjugation.linearQ (KWA4NahmPhysicalConnection.standardReference.1 p) (KWA4NahmPhysicalConnection.standardReference.2 p) (v.1 p) (v.2 p) (KWStaticKWReconstruction.derivatives v.1 p) (KWStaticKWReconstruction.derivatives v.2 p) 1 2 c = _
  fin_cases c <;>
    dsimp only [rowIdx, mSign, mCol, bSign1, bCol1, bSign2, bCol2, toCoord_apply, flatFun] <;>
    simp [KWA4NahmPhysicalConnection.standardReference, KWA4NahmTau.standardTriad,
      KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
      KWOperatorConjugation.linearB, KWOperatorConjugation.linearG,
      KWOperatorConjugation.gaugeS, KWOperatorConjugation.cov,
      KWStaticKWAlgebra.hodge, KWStaticKWAlgebra.bracket,
      Matrix.vecHead, Matrix.vecTail] <;>
    ring

theorem physicalLinear_row4 (v : KWTargetPerturbation.Correction)
    (p : KWTargetPerturbation.Point) (c : Fin 3) :
    KWL0321.Pstd v p 4 c =
      toCoord
        ((∑ k : Fin 4,
            M444 k (KWStaticKWReconstruction.derivatives v.1 p k,
                    KWStaticKWReconstruction.derivatives v.2 p k)) +
          (p 3)⁻¹ • B1444 (v.1 p, v.2 p))
        (rowIdx 4 c) := by
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, toCoord_M444, toCoord_B1444, Fin.sum_univ_four]
  change KWOperatorConjugation.linearQ (KWA4NahmPhysicalConnection.standardReference.1 p) (KWA4NahmPhysicalConnection.standardReference.2 p) (v.1 p) (v.2 p) (KWStaticKWReconstruction.derivatives v.1 p) (KWStaticKWReconstruction.derivatives v.2 p) 1 3 c = _
  fin_cases c <;>
    dsimp only [rowIdx, mSign, mCol, bSign1, bCol1, bSign2, bCol2, toCoord_apply, flatFun] <;>
    simp [KWA4NahmPhysicalConnection.standardReference, KWA4NahmTau.standardTriad,
      KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
      KWOperatorConjugation.linearB, KWOperatorConjugation.linearG,
      KWOperatorConjugation.gaugeS, KWOperatorConjugation.cov,
      KWStaticKWAlgebra.hodge, KWStaticKWAlgebra.bracket,
      Matrix.vecHead, Matrix.vecTail] <;>
    ring

theorem physicalLinear_row5 (v : KWTargetPerturbation.Correction)
    (p : KWTargetPerturbation.Point) (c : Fin 3) :
    KWL0321.Pstd v p 5 c =
      toCoord
        ((∑ k : Fin 4,
            M444 k (KWStaticKWReconstruction.derivatives v.1 p k,
                    KWStaticKWReconstruction.derivatives v.2 p k)) +
          (p 3)⁻¹ • B1444 (v.1 p, v.2 p))
        (rowIdx 5 c) := by
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, toCoord_M444, toCoord_B1444, Fin.sum_univ_four]
  change KWOperatorConjugation.linearQ (KWA4NahmPhysicalConnection.standardReference.1 p) (KWA4NahmPhysicalConnection.standardReference.2 p) (v.1 p) (v.2 p) (KWStaticKWReconstruction.derivatives v.1 p) (KWStaticKWReconstruction.derivatives v.2 p) 2 3 c = _
  fin_cases c <;>
    dsimp only [rowIdx, mSign, mCol, bSign1, bCol1, bSign2, bCol2, toCoord_apply, flatFun] <;>
    simp [KWA4NahmPhysicalConnection.standardReference, KWA4NahmTau.standardTriad,
      KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
      KWOperatorConjugation.linearB, KWOperatorConjugation.linearG,
      KWOperatorConjugation.gaugeS, KWOperatorConjugation.cov,
      KWStaticKWAlgebra.hodge, KWStaticKWAlgebra.bracket,
      Matrix.vecHead, Matrix.vecTail] <;>
    ring

theorem physicalLinear_row6 (v : KWTargetPerturbation.Correction)
    (p : KWTargetPerturbation.Point) (c : Fin 3) :
    KWL0321.Pstd v p 6 c =
      toCoord
        ((∑ k : Fin 4,
            M444 k (KWStaticKWReconstruction.derivatives v.1 p k,
                    KWStaticKWReconstruction.derivatives v.2 p k)) +
          (p 3)⁻¹ • B1444 (v.1 p, v.2 p))
        (rowIdx 6 c) := by
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, toCoord_M444, toCoord_B1444, Fin.sum_univ_four]
  change KWOperatorConjugation.linearG (KWA4NahmPhysicalConnection.standardReference.1 p) (KWA4NahmPhysicalConnection.standardReference.2 p) (v.1 p) (v.2 p) (KWStaticKWReconstruction.derivatives v.2 p) c = _
  fin_cases c <;>
    dsimp only [rowIdx, mSign, mCol, bSign1, bCol1, bSign2, bCol2, toCoord_apply, flatFun] <;>
    simp [KWA4NahmPhysicalConnection.standardReference, KWA4NahmTau.standardTriad,
      KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
      KWOperatorConjugation.linearB, KWOperatorConjugation.linearG,
      KWOperatorConjugation.gaugeS, KWOperatorConjugation.cov,
      KWStaticKWAlgebra.hodge, KWStaticKWAlgebra.bracket,
      Matrix.vecHead, Matrix.vecTail] <;>
    ring

theorem physicalLinear_row7 (v : KWTargetPerturbation.Correction)
    (p : KWTargetPerturbation.Point) (c : Fin 3) :
    KWL0321.Pstd v p 7 c =
      toCoord
        ((∑ k : Fin 4,
            M444 k (KWStaticKWReconstruction.derivatives v.1 p k,
                    KWStaticKWReconstruction.derivatives v.2 p k)) +
          (p 3)⁻¹ • B1444 (v.1 p, v.2 p))
        (rowIdx 7 c) := by
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, toCoord_M444, toCoord_B1444, Fin.sum_univ_four]
  change KWOperatorConjugation.gaugeS (KWA4NahmPhysicalConnection.standardReference.1 p) (KWA4NahmPhysicalConnection.standardReference.2 p) (v.1 p) (v.2 p) (KWStaticKWReconstruction.derivatives v.1 p) c = _
  fin_cases c <;>
    dsimp only [rowIdx, mSign, mCol, bSign1, bCol1, bSign2, bCol2, toCoord_apply, flatFun] <;>
    simp [KWA4NahmPhysicalConnection.standardReference, KWA4NahmTau.standardTriad,
      KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
      KWOperatorConjugation.linearB, KWOperatorConjugation.linearG,
      KWOperatorConjugation.gaugeS, KWOperatorConjugation.cov,
      KWStaticKWAlgebra.hodge, KWStaticKWAlgebra.bracket,
      Matrix.vecHead, Matrix.vecTail] <;>
    ring

/-- Entry-by-entry algebraic identity matching all 8 rows × 3 components of
`KWA1Operator.physicalLinear KWA4NahmPhysicalConnection.standardReference`
against `M444` and `B1444`. -/
theorem physicalLinear_eq_coord (v : KWTargetPerturbation.Correction)
    (p : KWTargetPerturbation.Point) (r : Fin 8) (c : Fin 3) :
    KWL0321.Pstd v p r c =
      toCoord
        ((∑ k : Fin 4,
            M444 k (KWStaticKWReconstruction.derivatives v.1 p k,
                    KWStaticKWReconstruction.derivatives v.2 p k)) +
          (p 3)⁻¹ • B1444 (v.1 p, v.2 p))
        (rowIdx r c) := by
  fin_cases r
  · exact physicalLinear_row0 v p c
  · exact physicalLinear_row1 v p c
  · exact physicalLinear_row2 v p c
  · exact physicalLinear_row3 v p c
  · exact physicalLinear_row4 v p c
  · exact physicalLinear_row5 v p c
  · exact physicalLinear_row6 v p c
  · exact physicalLinear_row7 v p c

theorem fderiv_eq_derivatives_corrOf
    (Ψ : KWTargetPerturbation.Point → State)
    (p : KWTargetPerturbation.Point) (hΨ : DifferentiableAt ℝ Ψ p) (k : Fin 4) :
    fderiv ℝ Ψ p (Pi.single k (1 : ℝ)) =
      (KWStaticKWReconstruction.derivatives (KWL0321.corrOf Ψ).1 p k,
       KWStaticKWReconstruction.derivatives (KWL0321.corrOf Ψ).2 p k) := by
  have h1 : DifferentiableAt ℝ (KWL0321.corrOf Ψ).1 p := hΨ.fst
  have h2 : DifferentiableAt ℝ (KWL0321.corrOf Ψ).2 p := hΨ.snd
  have hf1 : HasFDerivAt (KWL0321.corrOf Ψ).1
      ((ContinuousLinearMap.fst ℝ KWStaticKWAlgebra.Fields KWStaticKWAlgebra.Fields).comp
        (fderiv ℝ Ψ p)) p :=
    (ContinuousLinearMap.fst ℝ KWStaticKWAlgebra.Fields KWStaticKWAlgebra.Fields).hasFDerivAt.comp
      p hΨ.hasFDerivAt
  have hf2 : HasFDerivAt (KWL0321.corrOf Ψ).2
      ((ContinuousLinearMap.snd ℝ KWStaticKWAlgebra.Fields KWStaticKWAlgebra.Fields).comp
        (fderiv ℝ Ψ p)) p :=
    (ContinuousLinearMap.snd ℝ KWStaticKWAlgebra.Fields KWStaticKWAlgebra.Fields).hasFDerivAt.comp
      p hΨ.hasFDerivAt
  have hc : KWTargetPerturbation.coordinateVector k = Pi.single k (1 : ℝ) := rfl
  ext i c
  · have e1 : ((fderiv ℝ Ψ p) (KWTargetPerturbation.coordinateVector k)).1 i c =
        (fderiv ℝ (KWL0321.corrOf Ψ).1 p) (KWTargetPerturbation.coordinateVector k) i c :=
      congrArg (fun L => L (KWTargetPerturbation.coordinateVector k) i c) hf1.fderiv.symm
    rw [← hc, e1, KWA1PullbackJets.fderiv_coordinate (KWL0321.corrOf Ψ).1 p h1 k]
  · have e2 : ((fderiv ℝ Ψ p) (KWTargetPerturbation.coordinateVector k)).2 i c =
        (fderiv ℝ (KWL0321.corrOf Ψ).2 p) (KWTargetPerturbation.coordinateVector k) i c :=
      congrArg (fun L => L (KWTargetPerturbation.coordinateVector k) i c) hf2.fderiv.symm
    rw [← hc, e2, KWA1PullbackJets.fderiv_coordinate (KWL0321.corrOf Ψ).2 p h2 k]

/-- Pointwise equivalence between `KWL0321.Pstd (KWL0321.corrOf Ψ) p` and `Lcoord785 M444 B1444 Ψ p`
for any `Ψ` differentiable at `p`. -/
theorem pstd_corrOf_eq_lcoord785
    (Ψ : KWTargetPerturbation.Point → State)
    (p : KWTargetPerturbation.Point) (hΨ : DifferentiableAt ℝ Ψ p)
    (r : Fin 8) (c : Fin 3) :
    KWL0321.Pstd (KWL0321.corrOf Ψ) p r c =
      toCoord (Lcoord785 M444 B1444 Ψ p) (rowIdx r c) := by
  rw [physicalLinear_eq_coord (KWL0321.corrOf Ψ) p r c]
  unfold Lcoord785
  have hcorr : ((KWL0321.corrOf Ψ).1 p, (KWL0321.corrOf Ψ).2 p) = Ψ p := Prod.mk.eta
  have hsum :
      (∑ k : Fin 4,
          M444 k (KWStaticKWReconstruction.derivatives (KWL0321.corrOf Ψ).1 p k,
                  KWStaticKWReconstruction.derivatives (KWL0321.corrOf Ψ).2 p k)) =
        ∑ k : Fin 4, M444 k (fderiv ℝ Ψ p (Pi.single k (1 : ℝ))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fderiv_eq_derivatives_corrOf Ψ p hΨ k]
  rw [hsum, hcorr]

/-! ## (e) Cut443 / PhysLm0 Bridge Theorems on `Q0box k`, Off-Seam on `Slab`, and Under `C¹`
Literal SKELETON.lean header for (ii) (reported under (iii) due to the torus seam guard in `KWL0321.physT`):
```lean
/-- (ii) Kernel identity (778 CONTRACT.md:277-278): every u in the one-sided kernel set annihilates the raw operator on Slab. -/
theorem lcoord444_lift_eq_zero (k : ℕ) (lam : ℝ) :
    ∀ u ∈ KsetS1 k (KWL0321.PhysLm0 k) lam, ∀ p ∈ Slab, Lcoord785 M444 B1444 (lift k u) p = 0
```
-/

theorem T268_eq_lift_on_Q0box (k : ℕ) (u : MState k) :
    EqOn (T268 k u) (lift k u) (Q0box k) := by
  intro q hq
  simp only [T268, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hq, lift, dif_pos (Q0box_y hq)]

/-- On the open chart cube `Q0box k`, every `u ∈ KsetS1 k (PhysLm0 k) lam` satisfies
`Lcoord785 M444 B1444 (lift k u) p = 0`. -/
theorem lcoord444_lift_eq_zero_q0box (k : ℕ) (lam : ℝ) :
    ∀ u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam,
      ∀ p ∈ Q0box k, Lcoord785 M444 B1444 (lift k u) p = 0 := by
  intro u hu p hp
  have huDom : u ∈ KWL0321.DomT k := hu.1.2.1
  have hLm : KWL0321.PhysLm0 k u = 0 := hu.2
  have hm := congrFun hLm (proj k p (Q0box_y hp))
  simp only [Pi.zero_apply] at hm
  rw [KWL0321.PhysLm0, KWL0321.PhysLm_eq KWL0321.pstdLin k huDom,
      KWMW268N.chart_proj k hp, KWL0321.physT, if_pos hp] at hm
  have hnhds : Q0box k ∈ 𝓝 p := (KWL0321.Q0box_open k).mem_nhds hp
  have hev : T268 k u =ᶠ[𝓝 p] lift k u :=
    Filter.eventuallyEq_of_mem hnhds (T268_eq_lift_on_Q0box k u)
  have hdiffT : DifferentiableAt ℝ (T268 k u) p := (huDom p hp).differentiableAt hnhds
  have hL : Lcoord785 M444 B1444 (T268 k u) p = Lcoord785 M444 B1444 (lift k u) p := by
    simp only [Lcoord785, hev.fderiv_eq, T268_eq_lift_on_Q0box k u hp]
  rw [← hL]
  apply toCoord.injective
  rw [map_zero]
  ext idx
  rw [← rowIdx_idxRow_idxCol idx,
      ← pstd_corrOf_eq_lcoord785 (T268 k u) p hdiffT (idxRow idx) (idxCol idx),
      hm]
  rfl

theorem coe_chart_proj (k : ℕ) (p : KWTargetPerturbation.Point) (hp : p 3 ∈ Icc (0 : ℝ) 4)
    (j : Fin 3) :
    ((chart k (proj k p hp) (Fin.castSucc j) : ℝ) : AddCircle (2 * a k)) =
      ((p (Fin.castSucc j) : ℝ) : AddCircle (2 * a k)) := by
  have hj : ((Fin.castSucc j : Fin 4) : ℕ) < 3 := j.isLt
  have hcast : (⟨(Fin.castSucc j : ℕ), hj⟩ : Fin 3) = j := Fin.ext rfl
  simp only [chart, dif_pos hj, hcast, proj]
  exact (Equiv.symm_apply_apply (AddCircle.equivIco (2 * a k) (-a k))
    ((p (Fin.castSucc j) : ℝ) : AddCircle (2 * a k)))

theorem chart_proj_three (k : ℕ) (p : KWTargetPerturbation.Point) (hp : p 3 ∈ Icc (0 : ℝ) 4) :
    chart k (proj k p hp) 3 = p 3 := by
  have h3 : ¬ ((3 : Fin 4) : ℕ) < 3 := by decide
  simp [chart, dif_neg h3, proj]

theorem lift_add_chart_diff (k : ℕ) (u : MState k) (p : KWTargetPerturbation.Point)
    (hp : p 3 ∈ Icc (0 : ℝ) 4) (x : KWTargetPerturbation.Point) :
    lift k u (x + (p - chart k (proj k p hp))) = lift k u x := by
  let q := chart k (proj k p hp)
  have hq3 : q 3 = p 3 := chart_proj_three k p hp
  have hx3 : (x + (p - q)) 3 = x 3 := by
    simp only [Pi.add_apply, Pi.sub_apply, hq3, sub_self, add_zero]
  unfold lift
  by_cases hx : x 3 ∈ Icc (0 : ℝ) 4
  · have hxs : (x + (p - q)) 3 ∈ Icc (0 : ℝ) 4 := by rwa [hx3]
    rw [dif_pos hxs, dif_pos hx]
    congr 1
    refine Prod.ext (funext fun j => ?_) (Subtype.ext hx3)
    change ((x (Fin.castSucc j) + (p (Fin.castSucc j) - chart k (proj k p hp) (Fin.castSucc j)) : ℝ) :
        AddCircle (2 * a k)) = ((x (Fin.castSucc j) : ℝ) : AddCircle (2 * a k))
    rw [AddCircle.coe_add, AddCircle.coe_sub, coe_chart_proj k p hp j, sub_self, add_zero]
  · have hxs : (x + (p - q)) 3 ∉ Icc (0 : ℝ) 4 := by rwa [hx3]
    rw [dif_neg hxs, dif_neg hx]

/-- Off the torus seam (where `chart k (proj k p hp) ∈ Q0box k`), `2 * a k`-periodicity of `lift k u`
transfers `lcoord444_lift_eq_zero_q0box` to `p ∈ Slab`. -/
theorem lcoord444_lift_eq_zero_off_seam (k : ℕ) (lam : ℝ) :
    ∀ u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam,
      ∀ p ∈ Slab, ∀ (hp : p 3 ∈ Icc (0 : ℝ) 4),
        chart k (proj k p hp) ∈ Q0box k →
          Lcoord785 M444 B1444 (lift k u) p = 0 := by
  intro u hu p hpSlab hp hq0
  set q := chart k (proj k p hp)
  set s := p - q
  have hqs : q + s = p := add_sub_cancel q p
  have hshift : (fun x => lift k u (x + s)) = lift k u :=
    funext (lift_add_chart_diff k u p hp)
  have hdiff_p : DifferentiableAt ℝ (lift k u) (q + s) := by
    rw [hqs]
    exact (hu.1.1 p hpSlab).differentiableAt (Slab_open.mem_nhds hpSlab)
  have htr : HasFDerivAt (fun x : KWTargetPerturbation.Point => x + s)
      (ContinuousLinearMap.id ℝ KWTargetPerturbation.Point) q :=
    (hasFDerivAt_id q).add_const s
  have hcomp : HasFDerivAt ((lift k u) ∘ (fun x : KWTargetPerturbation.Point => x + s))
      ((fderiv ℝ (lift k u) (q + s)).comp (ContinuousLinearMap.id ℝ KWTargetPerturbation.Point)) q :=
    hdiff_p.hasFDerivAt.comp q htr
  have hfderiv : fderiv ℝ (lift k u) q = fderiv ℝ (lift k u) p := by
    have hf : fderiv ℝ (fun x => lift k u (x + s)) q =
        (fderiv ℝ (lift k u) (q + s)).comp (ContinuousLinearMap.id ℝ KWTargetPerturbation.Point) :=
      hcomp.fderiv
    rw [hshift, hqs, ContinuousLinearMap.comp_id] at hf
    exact hf
  have hval : lift k u q = lift k u p := by
    have hv := lift_add_chart_diff k u p hp q
    rw [hqs] at hv
    exact hv.symm
  have hq3 : q 3 = p 3 := chart_proj_three k p hp
  have hL : Lcoord785 M444 B1444 (lift k u) p = Lcoord785 M444 B1444 (lift k u) q := by
    simp only [Lcoord785, hfderiv, hval, hq3]
  rw [hL]
  exact lcoord444_lift_eq_zero_q0box k lam u hu q hq0

/-- Tangential shift by `ε` on the three torus coordinates `0, 1, 2`. -/
noncomputable def tangShift (p : KWTargetPerturbation.Point) (ε : ℝ) :
    KWTargetPerturbation.Point :=
  fun i => if (i : ℕ) < 3 then p i + ε else p i

theorem tangShift_three (p : KWTargetPerturbation.Point) (ε : ℝ) :
    tangShift p ε 3 = p 3 := by
  have h3 : ¬ ((3 : Fin 4) : ℕ) < 3 := by decide
  simp [tangShift, if_neg h3]

theorem tangShift_castSucc (p : KWTargetPerturbation.Point) (ε : ℝ) (j : Fin 3) :
    tangShift p ε (Fin.castSucc j) = p (Fin.castSucc j) + ε := by
  have hj : ((Fin.castSucc j : Fin 4) : ℕ) < 3 := j.isLt
  simp [tangShift, if_pos hj]

theorem chart_castSucc_mem_Ico (k : ℕ) (m : MPt k) (j : Fin 3) :
    chart k m (Fin.castSucc j) ∈ Ico (-a k) (-a k + 2 * a k) := by
  have hj : ((Fin.castSucc j : Fin 4) : ℕ) < 3 := j.isLt
  have hcast : (⟨(Fin.castSucc j : ℕ), hj⟩ : Fin 3) = j := Fin.ext rfl
  simp only [chart, dif_pos hj, hcast]
  exact (AddCircle.equivIco (2 * a k) (-a k) (m.1 j)).2

/-- Every point `p ∈ Slab` has a positive shift threshold `δ > 0` such that for all `ε ∈ Ioo 0 δ`,
`tangShift p ε ∈ Slab` and `chart k (proj k (tangShift p ε) _) ∈ Q0box k`. -/
theorem off_seam_shift_mem_q0box (k : ℕ) (p : KWTargetPerturbation.Point) (hp : p ∈ Slab) :
    ∃ δ > 0, ∀ ε ∈ Ioo (0 : ℝ) δ,
      ∀ (hε : tangShift p ε 3 ∈ Icc (0 : ℝ) 4),
        chart k (proj k (tangShift p ε) hε) ∈ Q0box k := by
  have hpIcc : p 3 ∈ Icc (0 : ℝ) 4 := ⟨hp.1.le, hp.2.le⟩
  set q := chart k (proj k p hpIcc)
  have hqIco (j : Fin 3) : q (Fin.castSucc j) ∈ Ico (-a k) (-a k + 2 * a k) :=
    chart_castSucc_mem_Ico k (proj k p hpIcc) j
  have hpos (j : Fin 3) : 0 < a k - q (Fin.castSucc j) := by
    have := (hqIco j).2; linarith
  let δ := min (a k - q (Fin.castSucc 0))
    (min (a k - q (Fin.castSucc 1)) (a k - q (Fin.castSucc 2)))
  have hδ : 0 < δ := lt_min (hpos 0) (lt_min (hpos 1) (hpos 2))
  refine ⟨δ, hδ, fun ε hε hε3 => ?_⟩
  have hε_lt (j : Fin 3) : ε < a k - q (Fin.castSucc j) := by
    fin_cases j
    · exact lt_of_lt_of_le hε.2 (min_le_left _ _)
    · exact lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
    · exact lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have hj : ((Fin.castSucc j : Fin 4) : ℕ) < 3 := j.isLt
    have hcast : (⟨(Fin.castSucc j : ℕ), hj⟩ : Fin 3) = j := Fin.ext rfl
    have hcoe :
        ((tangShift p ε (Fin.castSucc j) : ℝ) : AddCircle (2 * a k)) =
          ((q (Fin.castSucc j) + ε : ℝ) : AddCircle (2 * a k)) := by
      rw [tangShift_castSucc, AddCircle.coe_add, ← coe_chart_proj k p hpIcc j, ← AddCircle.coe_add]
    have hmem : q (Fin.castSucc j) + ε ∈ Ico (-a k) (-a k + 2 * a k) := by
      refine ⟨by linarith [(hqIco j).1, hε.1], by linarith [hε_lt j]⟩
    have hchart :
        chart k (proj k (tangShift p ε) hε3) (Fin.castSucc j) = q (Fin.castSucc j) + ε := by
      simp only [chart, dif_pos hj, hcast, proj]
      rw [hcoe, KWMW268N.equivIco_coe k hmem]
    rw [hchart]
    exact ⟨by linarith [(hqIco j).1, hε.1], by linarith [hε_lt j]⟩
  · rw [chart_proj_three, tangShift_three]; exact hp.1
  · rw [chart_proj_three, tangShift_three]; exact hp.2

theorem tendsto_tangShift (p : KWTargetPerturbation.Point) :
    Tendsto (tangShift p) (𝓝 0) (𝓝 p) := by
  rw [tendsto_pi_nhds]
  intro i
  unfold tangShift
  split_ifs
  · have h0 : Tendsto (fun ε : ℝ => p i + ε) (𝓝 0) (𝓝 (p i + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rwa [add_zero] at h0
  · exact tendsto_const_nhds

theorem continuousAt_Lcoord785
    (M : Fin 4 → State →L[ℝ] State) (B1 : State →L[ℝ] State)
    (Ψ : KWTargetPerturbation.Point → State) {p : KWTargetPerturbation.Point}
    (hp3 : p 3 ≠ 0) (hval : ContinuousAt Ψ p) (hf : ContinuousAt (fderiv ℝ Ψ) p) :
    ContinuousAt (Lcoord785 M B1 Ψ) p := by
  have hterm (m : Fin 4) :
      ContinuousAt (fun q => M m (fderiv ℝ Ψ q (Pi.single m 1))) p := by
    let E : (KWTargetPerturbation.Point →L[ℝ] State) →L[ℝ] State :=
      (M m).comp (ContinuousLinearMap.apply ℝ State (Pi.single m (1 : ℝ)))
    exact E.continuous.continuousAt.comp hf
  have hsum :
      ContinuousAt (fun q => ∑ m : Fin 4, M m (fderiv ℝ Ψ q (Pi.single m 1))) p := by
    have h4 : (fun q => ∑ m : Fin 4, M m (fderiv ℝ Ψ q (Pi.single m 1))) =
        fun q => M 0 (fderiv ℝ Ψ q (Pi.single 0 1)) +
          M 1 (fderiv ℝ Ψ q (Pi.single 1 1)) +
          M 2 (fderiv ℝ Ψ q (Pi.single 2 1)) +
          M 3 (fderiv ℝ Ψ q (Pi.single 3 1)) := by
      funext q; exact Fin.sum_univ_four _
    rw [h4]
    exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)
  have hB : ContinuousAt (fun q : KWTargetPerturbation.Point => (q 3)⁻¹ • B1 (Ψ q)) p :=
    ((continuous_apply 3).continuousAt.inv₀ hp3).smul (B1.continuous.continuousAt.comp hval)
  exact hsum.add hB

/-- If `u ∈ KsetS1 k (PhysLm0 k) lam` and `fderiv ℝ (lift k u)` is continuous at `p ∈ Slab`,
then `Lcoord785 M444 B1444 (lift k u) p = 0` (including on the torus seam). -/
theorem lcoord444_lift_eq_zero_of_continuousAt_fderiv (k : ℕ) (lam : ℝ)
    {u : MState k} (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    {p : KWTargetPerturbation.Point} (hp : p ∈ Slab)
    (hcont : ContinuousAt (fderiv ℝ (lift k u)) p) :
    Lcoord785 M444 B1444 (lift k u) p = 0 := by
  obtain ⟨δ, hδ, hshift⟩ := off_seam_shift_mem_q0box k p hp
  have hdiff_p : DifferentiableAt ℝ (lift k u) p :=
    (hu.1.1 p hp).differentiableAt (Slab_open.mem_nhds hp)
  have hcont_L : ContinuousAt (Lcoord785 M444 B1444 (lift k u)) p :=
    continuousAt_Lcoord785 M444 B1444 (lift k u) (ne_of_gt hp.1) hdiff_p.continuousAt hcont
  have htend :
      Tendsto (fun ε : ℝ => Lcoord785 M444 B1444 (lift k u) (tangShift p ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (Lcoord785 M444 B1444 (lift k u) p)) :=
    hcont_L.tendsto.comp ((tendsto_tangShift p).mono_left nhdsWithin_le_nhds)
  have hev :
      (fun ε : ℝ => Lcoord785 M444 B1444 (lift k u) (tangShift p ε)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun _ => (0 : State) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hpε : tangShift p ε ∈ Slab := by
      simp only [Slab, mem_setOf_eq, tangShift_three]; exact hp
    have hpεIcc : tangShift p ε 3 ∈ Icc (0 : ℝ) 4 := ⟨hpε.1.le, hpε.2.le⟩
    exact lcoord444_lift_eq_zero_off_seam k lam u hu (tangShift p ε) hpε hpεIcc (hshift ε hε hpεIcc)
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)

/-- Under `ContDiffOn ℝ 1 (lift k u) Slab` (the regularity supplied by U4b),
`Lcoord785 M444 B1444 (lift k u) p = 0` holds pointwise on all of `Slab`. -/
theorem lcoord444_lift_eq_zero_of_contDiffOn (k : ℕ) (lam : ℝ)
    {u : MState k} (hu : u ∈ KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) lam)
    (hc1 : ContDiffOn ℝ 1 (lift k u) Slab) :
    ∀ p ∈ Slab, Lcoord785 M444 B1444 (lift k u) p = 0 := by
  intro p hp
  have hcf : ContinuousOn (fderiv ℝ (lift k u)) Slab :=
    hc1.continuousOn_fderiv_of_isOpen Slab_open le_rfl
  exact lcoord444_lift_eq_zero_of_continuousAt_fderiv k lam hu hp
    (hcf.continuousAt (Slab_open.mem_nhds hp))

/-- On the torus seam (`chart k m ∉ Q0box k`), `KWL0321.physT` vanishes unconditionally by its
`if p ∈ Q0box k` guard, explaining why `PhysLm0 k u = 0` alone does not constrain the seam
without `C¹` continuity across the seam (U4b). -/
theorem physT_seam_eq_zero (k : ℕ) (f : KWA3OrdinaryParametrix.StateField)
    (m : MPt k) (hm : chart k m ∉ Q0box k) :
    KWL0321.physT k f (chart k m) = 0 := by
  simp [KWL0321.physT, if_neg hm]

end HordR444CoordinateOperator785
