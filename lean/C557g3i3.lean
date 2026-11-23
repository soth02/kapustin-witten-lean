/- oneshot-557 Bernstein conversion, group 3, interval [1/2, 1].
   Kernel check: 2^48 * P_g3[i][j]((U + W s)/D) = sum_k B_g3i3[k][i][j] s^k (1-s)^(48-k). -/
import D557g3P
import D557g3i3
namespace B557

theorem conv_g3i3 : convOK 8 P_g3 1 1 2 B_g3i3 = true := by
  decide +kernel

end B557
