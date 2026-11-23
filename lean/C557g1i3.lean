/- oneshot-557 Bernstein conversion, group 1, interval [1/2, 1].
   Kernel check: 2^48 * P_g1[i][j]((U + W s)/D) = sum_k B_g1i3[k][i][j] s^k (1-s)^(48-k). -/
import D557g1P
import D557g1i3
namespace B557

theorem conv_g1i3 : convOK 10 P_g1 1 1 2 B_g1i3 = true := by
  decide +kernel

end B557
