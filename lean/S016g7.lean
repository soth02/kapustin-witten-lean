/- oneshot-016 coefficient-matrix positivity, block 7: all 17 matrices B_g7[l]
   pass the fraction-free Schur check (strictly positive pivots). -/
import D016g7
namespace B016
open B557

theorem psd_g7 : allPsd 2 B_g7 = true := by
  decide +kernel

end B016
