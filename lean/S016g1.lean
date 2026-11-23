/- oneshot-016 coefficient-matrix positivity, block 1: all 17 matrices B_g1[l]
   pass the fraction-free Schur check (strictly positive pivots). -/
import D016g1
namespace B016
open B557

theorem psd_g1 : allPsd 10 B_g1 = true := by
  decide +kernel

end B016
