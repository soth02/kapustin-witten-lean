/-
Packet 054 -- frozen data interface for the ACTUAL accepted052 mode-one projectors.

`P0, P1, P2` are the constant 48x48 rational matrices produced by
`work/auto-kw-angular-052/computation/channel052.py :: projectors()`, i.e. the
Lagrange interpolation of `H = -Omega^2` at its eigenvalues 0, 1, 4, with
`Omega = [[J,-I],[I,J]]` the realification of the pinned mode-one operator `J`.

Every one of the 3*48*48 = 6912 exact rational entries of those matrices was
compared against the closed form used below; the receipt is
`build/parent/closed-form-correspondence.json` ("exact_match": true) and the raw
sparse rows are in `build/parent/projector-correspondence.json`.  Structure:

  * 24 "fixed" slots  (block b = i/3 with b % 4 in {1,2}): P1 acts as identity,
    P0 = P2 = 0 there;
  * 24 "paired" slots (b % 4 in {0,3}): they form 12 two-element orbits
    i <-> partner054 i = 45 - 3b + r (block 15-b, same r within the block), with a
    sign sgn054 i in {+1,-1} constant on each orbit, and
        P0 x i = (x i + sgn054 i * x (partner054 i)) / 2,
        P2 x i = (x i - sgn054 i * x (partner054 i)) / 2,  P1 x i = 0.

Ranks (traces) are 12 / 24 / 12, matching `channel052.sector_ranks()`.

This module contains DATA and combinatorial facts only.  It proves no algebraic
projector law, no Parseval identity and no derivative statement; those are
`ProjectorAlgebra054` and `ProjectedRegularity054`.
-/
import PiconeCoefficients053
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace KWProjector054

open Finset

/-- Block index `i / 3`, `0 ≤ blk054 i < 16`. -/
def blk054 (i : Fin 48) : ℕ := (i : ℕ) / 3

/-- The 24 slots on which `P0` and `P2` act and `P1` vanishes. -/
def paired054 (i : Fin 48) : Bool := decide (blk054 i % 4 = 0) || decide (blk054 i % 4 = 3)

/-- Orbit partner: block `15 - b`, same position `r` inside the block.  Only used
where `paired054 i = true`.

Marked `noncomputable` on purpose: the `omega` proof embedded in the `Fin 48`
literal makes Lean's CODE GENERATOR emit a `_cstage1` constant carrying the
erasure artifact `lcProof`.  That is a compilation artifact with no logical
content, but it would pollute the strict transitive-axiom gate in
`probes/EnvironmentCensus054.lean`.  Suppressing code generation removes it;
kernel reduction (which is what `decide` below actually uses) is unaffected. -/
noncomputable def partner054 (i : Fin 48) : Fin 48 :=
  ⟨45 - 3 * ((i : ℕ) / 3) + (i : ℕ) % 3, by have := i.isLt; omega⟩

/-- Boolean form of the orbit sign, so that it can be settled by `decide`. -/
def sgnPos054 (i : Fin 48) : Bool :=
  if blk054 i % 4 = 0 then decide (8 ≤ blk054 i) else decide (blk054 i < 8)

/-- The orbit sign as a real number, `+1` or `-1`. -/
noncomputable def sgn054 (i : Fin 48) : ℝ := if sgnPos054 i then 1 else -1

/-- The involution of `Fin 48` that swaps each paired orbit and fixes the rest.
`noncomputable` for the same code-generation reason as `partner054`. -/
noncomputable def m054 (i : Fin 48) : Fin 48 := if paired054 i then partner054 i else i

/-- The literal action of the three accepted projectors on `Fin 48 → ℝ`.
`k = 1` is the 24-dimensional fixed sector; `k = 0` and `k = 2` are the
symmetric / antisymmetric halves of each two-element orbit. -/
noncomputable def project054 (k : Fin 3) (x : Fin 48 → ℝ) (i : Fin 48) : ℝ :=
  if (k : ℕ) = 1 then (if paired054 i then 0 else x i)
  else if paired054 i then
    (x i + (if (k : ℕ) = 0 then sgn054 i else -sgn054 i) * x (partner054 i)) / 2
  else 0

/-- The literal Euclidean square norm on `Fin 48 → ℝ`.  Never a supremum norm. -/
noncomputable def sqNorm054 (x : Fin 48 → ℝ) : ℝ := ∑ i : Fin 48, (x i) ^ 2

/-! ### Evaluation lemmas (the frozen API used by both lanes) -/

theorem project054_zero (x : Fin 48 → ℝ) (i : Fin 48) :
    project054 0 x i = if paired054 i then (x i + sgn054 i * x (partner054 i)) / 2 else 0 := by
  simp [project054]

theorem project054_one (x : Fin 48 → ℝ) (i : Fin 48) :
    project054 1 x i = if paired054 i then 0 else x i := by
  simp [project054]

theorem project054_two (x : Fin 48 → ℝ) (i : Fin 48) :
    project054 2 x i = if paired054 i then (x i - sgn054 i * x (partner054 i)) / 2 else 0 := by
  have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  by_cases hp : paired054 i
  · simp [project054, h2, hp]; ring
  · simp [project054, h2, hp]

/-! ### Combinatorial facts about the orbit structure (kernel-checked by `decide`) -/

theorem partner054_involutive : ∀ i : Fin 48, paired054 i = true → partner054 (partner054 i) = i := by
  decide

theorem partner054_paired : ∀ i : Fin 48, paired054 i = true → paired054 (partner054 i) = true := by
  decide

theorem partner054_ne : ∀ i : Fin 48, paired054 i = true → partner054 i ≠ i := by
  decide

theorem sgnPos054_partner : ∀ i : Fin 48, paired054 i = true →
    sgnPos054 (partner054 i) = sgnPos054 i := by
  decide

theorem m054_involutive : Function.Involutive m054 := by
  intro i; revert i; decide

theorem sgn054_partner {i : Fin 48} (h : paired054 i = true) :
    sgn054 (partner054 i) = sgn054 i := by
  simp [sgn054, sgnPos054_partner i h]

theorem sgn054_mul_self (i : Fin 48) : sgn054 i * sgn054 i = 1 := by
  unfold sgn054; by_cases h : sgnPos054 i = true <;> simp [h]

theorem m054_of_paired {i : Fin 48} (h : paired054 i = true) : m054 i = partner054 i := by
  simp [m054, h]

theorem m054_of_fixed {i : Fin 48} (h : paired054 i = false) : m054 i = i := by
  simp [m054, h]

/-- Provenance: the three ranks are `12, 24, 12` (`channel052.sector_ranks()`).
`P1` is the identity on exactly the 24 unpaired slots. -/
theorem card_fixed054 : (Finset.univ.filter (fun i : Fin 48 => paired054 i = false)).card = 24 := by
  decide

theorem card_paired054 : (Finset.univ.filter (fun i : Fin 48 => paired054 i = true)).card = 24 := by
  decide

end KWProjector054

#print axioms KWProjector054.partner054_involutive
#print axioms KWProjector054.m054_involutive
#print axioms KWProjector054.project054_two
#print axioms KWProjector054.card_fixed054
