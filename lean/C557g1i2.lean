/- oneshot-557 Bernstein conversion, group 1, interval [1/4, 1/2].
   Kernel check: 4^48 * P_g1[i][j]((U + W s)/D) = sum_k B_g1i2[k][i][j] s^k (1-s)^(48-k). -/
import D557g1P
import D557g1i2
namespace B557

theorem conv_g1i2 : convOK 10 P_g1 1 1 4 B_g1i2 = true := by
  decide +kernel

end B557
