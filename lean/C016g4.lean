/- oneshot-016 Bernstein conversion, block 4 (2x2), interval [0, 1].
   Kernel check: P_g4[a][b](s) = sum_l B_g4[l][a][b] s^l (1-s)^(16-l) for all a, b. -/
import D016Q
import D016g4
namespace B016
open B557

theorem conv_g4 : convN 16 2 P_g4 0 1 1 B_g4 = true := by
  decide +kernel

end B016
