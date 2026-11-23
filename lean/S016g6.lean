/- oneshot-016 coefficient-matrix positivity, block 6: all 17 matrices B_g6[l]
   pass the fraction-free Schur check (strictly positive pivots). -/
import D016g6
namespace B016
open B557

theorem psd_g6 : allPsd 4 B_g6 = true := by
  decide +kernel

end B016
