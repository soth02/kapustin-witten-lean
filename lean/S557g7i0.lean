/- oneshot-557 coefficient-matrix positivity, group 7, interval [0, 1]:
   all 49 matrices B_g7i0[k] pass the fraction-free Schur check (positive pivots). -/
import D557g7i0
namespace B557

theorem psd_g7i0 : allPsd 2 B_g7i0 = true := by
  decide +kernel

end B557
