/- oneshot-016 coefficient-matrix positivity, block 4: all 17 matrices B_g4[l]
   pass the fraction-free Schur check (strictly positive pivots). -/
import D016g4
namespace B016
open B557

theorem psd_g4 : allPsd 2 B_g4 = true := by
  decide +kernel

end B016
