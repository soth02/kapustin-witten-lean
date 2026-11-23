/- oneshot-016 Bernstein conversion, block 6 (4x4), interval [0, 1].
   Kernel check: P_g6[a][b](s) = sum_l B_g6[l][a][b] s^l (1-s)^(16-l) for all a, b. -/
import D016Q
import D016g6
namespace B016
open B557

theorem conv_g6 : convN 16 4 P_g6 0 1 1 B_g6 = true := by
  decide +kernel

end B016
