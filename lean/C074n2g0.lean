/- oneshot-074 Bernstein conversion, n = 2, block 0: per interval [U/D, (U+W)/D] the kernel
   checks D^16 * Q_n2g0[i][j]((U + W s)/D) = sum_k B[k][i][j] s^k (1-s)^(16-k) for all i, j. -/
import D074n2g0
namespace B074
open B557

theorem conv_n2g0i0 : convN 16 8 Q_n2g0 0 1 4 B_n2g0i0 = true := by
  decide +kernel

theorem conv_n2g0i1 : convN 16 8 Q_n2g0 1 1 4 B_n2g0i1 = true := by
  decide +kernel

theorem conv_n2g0i2 : convN 16 8 Q_n2g0 1 1 2 B_n2g0i2 = true := by
  decide +kernel

end B074
