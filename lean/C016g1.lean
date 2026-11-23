/- oneshot-016 Bernstein conversion, block 1 (10x10), interval [0, 1].
   Kernel check: P_g1[a][b](s) = sum_l B_g1[l][a][b] s^l (1-s)^(16-l) for all a, b. -/
import D016Q
import D016g1
namespace B016
open B557

theorem conv_g1 : convN 16 10 P_g1 0 1 1 B_g1 = true := by
  decide +kernel

end B016
