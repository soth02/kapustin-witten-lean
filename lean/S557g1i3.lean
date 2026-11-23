/- oneshot-557 coefficient-matrix positivity, group 1, interval [1/2, 1]:
   all 49 matrices B_g1i3[k] pass the fraction-free Schur check (positive pivots). -/
import D557g1i3
namespace B557

theorem psd_g1i3 : allPsd 10 B_g1i3 = true := by
  decide +kernel

end B557
