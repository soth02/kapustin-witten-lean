/-
Packet 100 -- frozen data module.

The three real-valued definitions below are the frozen 100 plan's literal
mathematical text.  Nothing here redefines `R096`, `S096`, `p096`, `half096`,
`physForm096` or `physFormN099`: `pack100` only reads the two real 24-vectors
into the ACTUAL `Fin 48` coordinates used by the accepted 096/099 forms, and
`potential100` is the pointwise scalar the energy route consumes.

  mass100 u v      = Σ (u i² + v i²)                    (the Euclidean square)
  pack100 u v      = (u, v) as one Fin 48 vector        (real coordinates first)
  potential100 n h = u·R u + v·R v + (n²/p + 2)·mass + 2n·(v·S u)

`noncomputable` on every real-valued definition (PI check angular-054-claude-02).
-/
import UniformData099

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPotential100

open Finset

noncomputable def mass100 (u v : Fin 24 → ℝ) : ℝ :=
  ∑ i : Fin 24, ((u i)^2 + (v i)^2)

noncomputable def pack100 (u v : Fin 24 → ℝ) (a : Fin 48) : ℝ :=
  if a.val < 24 then u (KWPhysK2096.half096 a)
  else v (KWPhysK2096.half096 a)

noncomputable def potential100 (n h : ℝ) (u v : Fin 24 → ℝ) : ℝ :=
  (∑ i : Fin 24, ∑ j : Fin 24,
    (u i * KWPhysK2096.R096 h i j * u j
      + v i * KWPhysK2096.R096 h i j * v j))
  + (n^2 / KWPhysK2096.p096 h + 2) * mass100 u v
  + 2 * n * (∑ i : Fin 24, ∑ j : Fin 24,
    v i * KWPhysK2096.S096 h i j * u j)

end KWPotential100
