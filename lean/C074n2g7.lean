/- oneshot-074 Bernstein conversion, n = 2, block 7: per interval [U/D, (U+W)/D] the kernel
   checks D^16 * Q_n2g7[i][j]((U + W s)/D) = sum_k B[k][i][j] s^k (1-s)^(16-k) for all i, j. -/
import D074n2g7
namespace B074
open B557

theorem conv_n2g7i0 : convN 16 2 Q_n2g7 0 1 4 B_n2g7i0 = true := by
  decide +kernel

theorem conv_n2g7i1 : convN 16 2 Q_n2g7 1 1 4 B_n2g7i1 = true := by
  decide +kernel

theorem conv_n2g7i2 : convN 16 2 Q_n2g7 1 1 2 B_n2g7i2 = true := by
  decide +kernel

end B074
