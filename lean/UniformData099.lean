/-
Packet 099 -- the winding-parameter family of physical mode matrices.

Every object below extends the ACTUAL reviewed-096 physical matrix
`KWPhysK2096.Kphys2_096`, which is defined from the accepted 055 actions and
their genuine derivatives along the square-root curve.  Nothing here redefines
`R096`, `S096`, `p096` or `half096`, and nothing is defined from a desired
answer.  The bytes of the four declarations below are the frozen 099 plan's
literal text.

  diagN099 n h = R096 h + (n^2/p + 2) I          (n = 2 gives Rd096)
  KphysN099 n h = [[diagN099, -n S096], [n S096, diagN099]]
  physFormN099 n h z = z^T KphysN099 z            (explicit Euclidean sum)
  Q099 h = [[0, -S096], [S096, 0]]                (the pure coupling part)

`noncomputable` on every real-valued definition (PI check angular-054-claude-02).
-/
import PhysicalData096

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWUniform099

open Finset

noncomputable def diagN099 (n h : Real) (i j : Fin 24) : Real :=
  KWPhysK2096.R096 h i j +
    (if i = j then n^2 / KWPhysK2096.p096 h + 2 else 0)

noncomputable def KphysN099 (n h : Real) (a b : Fin 48) : Real :=
  if a.val < 24 then
    (if b.val < 24 then diagN099 n h (KWPhysK2096.half096 a) (KWPhysK2096.half096 b)
     else -n * KWPhysK2096.S096 h (KWPhysK2096.half096 a) (KWPhysK2096.half096 b))
  else
    (if b.val < 24 then n * KWPhysK2096.S096 h (KWPhysK2096.half096 a) (KWPhysK2096.half096 b)
     else diagN099 n h (KWPhysK2096.half096 a) (KWPhysK2096.half096 b))

noncomputable def physFormN099 (n h : Real) (z : Fin 48 → Real) : Real :=
  ∑ a : Fin 48, ∑ b : Fin 48, z a * KphysN099 n h a b * z b

noncomputable def Q099 (h : Real) (a b : Fin 48) : Real :=
  if a.val < 24 then
    (if b.val < 24 then 0
     else -KWPhysK2096.S096 h (KWPhysK2096.half096 a) (KWPhysK2096.half096 b))
  else
    (if b.val < 24 then KWPhysK2096.S096 h (KWPhysK2096.half096 a) (KWPhysK2096.half096 b)
     else 0)

/-- The quadratic form of the pure coupling part, in the same Euclidean
coordinates as `physFormN099`. -/
noncomputable def qForm099 (h : Real) (z : Fin 48 → Real) : Real :=
  ∑ a : Fin 48, ∑ b : Fin 48, z a * Q099 h a b * z b

end KWUniform099
