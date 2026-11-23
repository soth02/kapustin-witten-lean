/- oneshot-557 Bernstein conversion, group 3, interval [1/4, 1/2].
   Kernel check: 4^48 * P_g3[i][j]((U + W s)/D) = sum_k B_g3i2[k][i][j] s^k (1-s)^(48-k). -/
import D557g3P
import D557g3i2
namespace B557

theorem conv_g3i2 : convOK 8 P_g3 1 1 4 B_g3i2 = true := by
  decide +kernel

end B557
