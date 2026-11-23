/- oneshot-557 coefficient-matrix positivity, group 5, interval [0, 1]:
   all 49 matrices B_g5i0[k] pass the fraction-free Schur check (positive pivots). -/
import D557g5i0
namespace B557

theorem psd_g5i0 : allPsd 4 B_g5i0 = true := by
  decide +kernel

end B557
