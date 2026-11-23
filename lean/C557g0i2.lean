/- oneshot-557 Bernstein conversion, group 0, interval [1/4, 1/2].
   Kernel check: 4^48 * P_g0[i][j]((U + W s)/D) = sum_k B_g0i2[k][i][j] s^k (1-s)^(48-k). -/
import D557g0P
import D557g0i2
namespace B557

theorem conv_g0i2 : convOK 8 P_g0 1 1 4 B_g0i2 = true := by
  decide +kernel

end B557
