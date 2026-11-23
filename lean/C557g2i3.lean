/- oneshot-557 Bernstein conversion, group 2, interval [1/2, 1].
   Kernel check: 2^48 * P_g2[i][j]((U + W s)/D) = sum_k B_g2i3[k][i][j] s^k (1-s)^(48-k). -/
import D557g2P
import D557g2i3
namespace B557

theorem conv_g2i3 : convOK 10 P_g2 1 1 2 B_g2i3 = true := by
  decide +kernel

end B557
