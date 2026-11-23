/- oneshot-557 Bernstein conversion, group 0, interval [0, 1/8].
   Kernel check: 8^48 * P_g0[i][j]((U + W s)/D) = sum_k B_g0i0[k][i][j] s^k (1-s)^(48-k). -/
import D557g0P
import D557g0i0
namespace B557

theorem conv_g0i0 : convOK 8 P_g0 0 1 8 B_g0i0 = true := by
  decide +kernel

end B557
