/- oneshot-016 Bernstein conversion, block 0 (8x8), interval [0, 1].
   Kernel check: P_g0[a][b](s) = sum_l B_g0[l][a][b] s^l (1-s)^(16-l) for all a, b. -/
import D016Q
import D016g0
namespace B016
open B557

theorem conv_g0 : convN 16 8 P_g0 0 1 1 B_g0 = true := by
  decide +kernel

end B016
