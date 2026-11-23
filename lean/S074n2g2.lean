/- oneshot-074 coefficient-matrix positivity, n = 2, block 2: per interval, each of the 17
   matrices is positive definite (strict fraction-free Schur pivots) or exactly zero. -/
import D074n2g2
namespace B074
open B557

theorem psd_n2g2i0 : allPsd0 10 B_n2g2i0 = true := by
  decide +kernel

theorem psd_n2g2i1 : allPsd0 10 B_n2g2i1 = true := by
  decide +kernel

theorem psd_n2g2i2 : allPsd0 10 B_n2g2i2 = true := by
  decide +kernel

end B074
