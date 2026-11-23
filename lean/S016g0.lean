/- oneshot-016 coefficient-matrix positivity, block 0: all 17 matrices B_g0[l]
   pass the fraction-free Schur check (strictly positive pivots). -/
import D016g0
namespace B016
open B557

theorem psd_g0 : allPsd 8 B_g0 = true := by
  decide +kernel

end B016
