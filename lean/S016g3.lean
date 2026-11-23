/- oneshot-016 coefficient-matrix positivity, block 3: all 17 matrices B_g3[l]
   pass the fraction-free Schur check (strictly positive pivots). -/
import D016g3
namespace B016
open B557

theorem psd_g3 : allPsd 8 B_g3 = true := by
  decide +kernel

end B016
