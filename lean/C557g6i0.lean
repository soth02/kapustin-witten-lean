/- oneshot-557 Bernstein conversion, group 6, interval [0, 1].
   Kernel check: 1^48 * P_g6[i][j]((U + W s)/D) = sum_k B_g6i0[k][i][j] s^k (1-s)^(48-k). -/
import D557g6P
import D557g6i0
namespace B557

theorem conv_g6i0 : convOK 4 P_g6 0 1 1 B_g6i0 = true := by
  decide +kernel

end B557
