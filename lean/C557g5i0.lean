/- oneshot-557 Bernstein conversion, group 5, interval [0, 1].
   Kernel check: 1^48 * P_g5[i][j]((U + W s)/D) = sum_k B_g5i0[k][i][j] s^k (1-s)^(48-k). -/
import D557g5P
import D557g5i0
namespace B557

theorem conv_g5i0 : convOK 4 P_g5 0 1 1 B_g5i0 = true := by
  decide +kernel

end B557
