/- oneshot-074 coefficient-matrix positivity, n = 2, block 7: per interval, each of the 17
   matrices is positive definite (strict fraction-free Schur pivots) or exactly zero. -/
import D074n2g7
namespace B074
open B557

theorem psd_n2g7i0 : allPsd0 2 B_n2g7i0 = true := by
  decide +kernel

theorem psd_n2g7i1 : allPsd0 2 B_n2g7i1 = true := by
  decide +kernel

theorem psd_n2g7i2 : allPsd0 2 B_n2g7i2 = true := by
  decide +kernel

end B074
