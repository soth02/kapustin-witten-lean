/- oneshot-557 Bernstein conversion, group 7, interval [0, 1].
   Kernel check: 1^48 * P_g7[i][j]((U + W s)/D) = sum_k B_g7i0[k][i][j] s^k (1-s)^(48-k). -/
import D557g7P
import D557g7i0
namespace B557

theorem conv_g7i0 : convOK 2 P_g7 0 1 1 B_g7i0 = true := by
  decide +kernel

end B557
