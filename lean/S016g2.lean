/- oneshot-016 coefficient-matrix positivity, block 2: all 17 matrices B_g2[l]
   pass the fraction-free Schur check (strictly positive pivots). -/
import D016g2
namespace B016
open B557

theorem psd_g2 : allPsd 10 B_g2 = true := by
  decide +kernel

end B016
