/- oneshot-557 Bernstein conversion, group 2, interval [1/8, 1/4].
   Kernel check: 8^48 * P_g2[i][j]((U + W s)/D) = sum_k B_g2i1[k][i][j] s^k (1-s)^(48-k). -/
import D557g2P
import D557g2i1
namespace B557

theorem conv_g2i1 : convOK 10 P_g2 1 1 8 B_g2i1 = true := by
  decide +kernel

end B557
