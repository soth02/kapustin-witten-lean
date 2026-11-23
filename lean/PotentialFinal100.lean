/-
Packet 100 -- **P100**, the frozen primary event, unconditional.

All three suppliers are discharged:
  * lane A  `KWPotential100.physicalK2_nonneg100`  (ACTUAL mode-two base sign)
  * lane B  `KWSkew100.S096_skew100`               (ACTUAL coupling transpose)
  * lane C  `KWExpand100.mass_eq100` / `form_eq100` (coordinate interface)
and joined with the ACCEPTED 099 comparison through
`KWPotential100.potential_lower_of_suppliers`.

No structural, positivity, coefficient, Gram, integrability or endpoint premise
survives in the statement below.  `potential100` is the pointwise ALGEBRAIC
scalar of the frozen data module, not a post-integration energy.
-/
import PotentialJoin100
import PhysicalK2Sign100
import ActualSkew100
import PotentialExpansion100

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPotential100

open Finset

/-- **P100.**  For every real `n ≥ 2`, every interior height `0 < h < 1` and
every pair of real 24-vectors `u, v`, the ACTUAL scalar angular potential is at
least `(n-2)^2 / p` times the Euclidean mass, with `p = 1 - h^2`. -/
theorem actual_potential_lower100 (n h : ℝ) (hn : 2 ≤ n)
    (h0 : 0 < h) (h1 : h < 1) (u v : Fin 24 → ℝ) :
    (n - 2) ^ 2 / KWPhysK2096.p096 h * mass100 u v
      ≤ potential100 n h u v :=
  potential_lower_of_suppliers n h hn h0 h1 u v
    (physicalK2_nonneg100 h h0 h1 (pack100 u v))
    (KWExpand100.mass_eq100 u v)
    (KWExpand100.form_eq100 n h u v (fun i j => KWSkew100.S096_skew100 h0 h1 i j))

/-- **Required supporting interface (1).**  The frozen scalar potential IS the
accepted 099 family form evaluated at the packed real coordinates.  The lane-C
identity's only premise, the explicit skewness of the ACTUAL coupling, is
discharged here by lane B, so nothing remains. -/
theorem potential_eq_physFormN100 (n h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (u v : Fin 24 → ℝ) :
    potential100 n h u v = KWUniform099.physFormN099 n h (pack100 u v) :=
  KWExpand100.form_eq100 n h u v (fun i j => KWSkew100.S096_skew100 h0 h1 i j)

/-- **Required supporting interface (2).**  The packed vector's Euclidean square
is the frozen mass. -/
theorem pack_mass100 (u v : Fin 24 → ℝ) :
    (∑ a : Fin 48, (pack100 u v a) ^ 2) = mass100 u v :=
  KWExpand100.mass_eq100 u v

end KWPotential100
