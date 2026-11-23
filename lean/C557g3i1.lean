/- oneshot-557 Bernstein conversion, group 3, interval [1/8, 1/4].
   Kernel check: 8^48 * P_g3[i][j]((U + W s)/D) = sum_k B_g3i1[k][i][j] s^k (1-s)^(48-k). -/
import D557g3P
import D557g3i1
namespace B557

theorem conv_g3i1 : convOK 8 P_g3 1 1 8 B_g3i1 = true := by
  decide +kernel

end B557
