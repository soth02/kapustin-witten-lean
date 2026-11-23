/- oneshot-016 base: degree-parametrised Bernstein conversion check and block extraction.
   Core Lean only (imports the oneshot-557 base B557Fun: padd/pmul/hc/bf/om/pget/colOf/allPsd).
   The 557 checker convOK hard-codes degree 48; convN takes the degree N as an argument
   (convN 48 = convOK). Evaluated by the kernel through decide +kernel. Soundness: B016Sound. -/
import B557Fun
set_option autoImplicit false
-- kernel evaluation only: every def is noncomputable, so no compiler internals enter the census
namespace B016
open B557

/-- Entrywise: D^N * P_ij((U + W s)/D) = sum_k B_k[i][j] s^k (1-s)^(N-k), as polynomials in s. -/
noncomputable def convN (N n : Nat) (P : Raw3) (U W D : Int) (B : Raw3) : Bool :=
  decide (B.length = N + 1) && (List.range n).all fun i => (List.range n).all fun j =>
    decide ((pget P i j).length = N + 1) &&
      allZero (psub (hc [U, W] D (pget P i j)) (bf (colOf B i j)))

/-- The square sub-block of the data matrix Q on the index list blk (entry (a,b) is Q[blk a][blk b]). -/
noncomputable def ext (Q : Raw3) (blk : List Nat) : Raw3 :=
  blk.map fun i => blk.map fun j => (Q.getD i []).getD j []

end B016
