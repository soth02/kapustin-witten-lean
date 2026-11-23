/- oneshot-557 coefficient-matrix positivity, group 4, interval [0, 1]:
   all 49 matrices B_g4i0[k] pass the fraction-free Schur check (positive pivots). -/
import D557g4i0
namespace B557

theorem psd_g4i0 : allPsd 2 B_g4i0 = true := by
  decide +kernel

end B557
