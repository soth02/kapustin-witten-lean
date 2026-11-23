/- oneshot-074 Bernstein conversion, n = 3, block 1: per interval [U/D, (U+W)/D] the kernel
   checks D^16 * Q_n3g1[i][j]((U + W s)/D) = sum_k B[k][i][j] s^k (1-s)^(16-k) for all i, j. -/
import D074n3g1
namespace B074
open B557

theorem conv_n3g1i0 : convN 16 10 Q_n3g1 0 1 1 B_n3g1i0 = true := by
  decide +kernel

end B074
