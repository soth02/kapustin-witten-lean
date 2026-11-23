/- oneshot-557 Bernstein conversion, group 2, interval [1/4, 1/2].
   Kernel check: 4^48 * P_g2[i][j]((U + W s)/D) = sum_k B_g2i2[k][i][j] s^k (1-s)^(48-k). -/
import D557g2P
import D557g2i2
namespace B557

theorem conv_g2i2 : convOK 10 P_g2 1 1 4 B_g2i2 = true := by
  decide +kernel

end B557
