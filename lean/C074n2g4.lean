/- oneshot-074 Bernstein conversion, n = 2, block 4: per interval [U/D, (U+W)/D] the kernel
   checks D^16 * Q_n2g4[i][j]((U + W s)/D) = sum_k B[k][i][j] s^k (1-s)^(16-k) for all i, j. -/
import D074n2g4
namespace B074
open B557

theorem conv_n2g4i0 : convN 16 2 Q_n2g4 0 1 4 B_n2g4i0 = true := by
  decide +kernel

theorem conv_n2g4i1 : convN 16 2 Q_n2g4 1 1 4 B_n2g4i1 = true := by
  decide +kernel

theorem conv_n2g4i2 : convN 16 2 Q_n2g4 1 1 2 B_n2g4i2 = true := by
  decide +kernel

end B074
