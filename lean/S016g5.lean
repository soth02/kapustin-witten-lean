/- oneshot-016 coefficient-matrix positivity, block 5: all 17 matrices B_g5[l]
   pass the fraction-free Schur check (strictly positive pivots). -/
import D016g5
namespace B016
open B557

theorem psd_g5 : allPsd 4 B_g5 = true := by
  decide +kernel

end B016
