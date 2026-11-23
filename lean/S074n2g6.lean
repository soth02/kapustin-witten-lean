/- oneshot-074 coefficient-matrix positivity, n = 2, block 6: per interval, each of the 17
   matrices is positive definite (strict fraction-free Schur pivots) or exactly zero. -/
import D074n2g6
namespace B074
open B557

theorem psd_n2g6i0 : allPsd0 4 B_n2g6i0 = true := by
  decide +kernel

theorem psd_n2g6i1 : allPsd0 4 B_n2g6i1 = true := by
  decide +kernel

theorem psd_n2g6i2 : allPsd0 4 B_n2g6i2 = true := by
  decide +kernel

end B074
