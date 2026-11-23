/- oneshot-074 coefficient-matrix positivity, n = 3, block 4: per interval, each of the 17
   matrices is positive definite (strict fraction-free Schur pivots) or exactly zero. -/
import D074n3g4
namespace B074
open B557

theorem psd_n3g4i0 : allPsd0 2 B_n3g4i0 = true := by
  decide +kernel

end B074
