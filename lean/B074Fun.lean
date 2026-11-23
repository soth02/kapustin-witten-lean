/- oneshot-074 base: degree-generic Bernstein conversion check and a coefficient-matrix check that
   accepts a positive definite matrix (fraction-free Schur pivots, B557.psdOK) or the exact zero matrix.
   Builds on B557Fun (oneshot-557, imported read-only). Kernel evaluation only (decide +kernel);
   every def is noncomputable, so no compiler internals enter the census. Soundness: B074Sound. -/
import B557Fun
set_option autoImplicit false

namespace B074
open B557

/-- Entrywise: D^N * P_ij((U + W s)/D) = sum_k B_k[i][j] s^k (1-s)^(N-k), as polynomials in s
    (P_ij has N+1 coefficients, B has N+1 matrices). -/
noncomputable def convN (N n : Nat) (P : Raw3) (U W D : Int) (B : Raw3) : Bool :=
  decide (B.length = N + 1) && (List.range n).all fun i => (List.range n).all fun j =>
    decide ((pget P i j).length = N + 1) && allZero (psub (hc [U, W] D (pget P i j)) (bf (colOf B i j)))

/-- The n x n zigzag matrix M is exactly zero. -/
noncomputable def zeroOK (n : Nat) (M : List (List Nat)) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => decide (zget M i j = 0)

/-- M is the zero matrix, or positive definite by strictly positive fraction-free Schur pivots. -/
noncomputable def psd0OK (n : Nat) (M : List (List Nat)) : Bool :=
  zeroOK n M || psdOK n (dec n M)

noncomputable def allPsd0 (n : Nat) (B : Raw3) : Bool := B.all fun M => psd0OK n M

end B074
