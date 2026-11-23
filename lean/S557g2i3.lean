/- oneshot-557 coefficient-matrix positivity, group 2, interval [1/2, 1]:
   all 49 matrices B_g2i3[k] pass the fraction-free Schur check (positive pivots). -/
import D557g2i3
namespace B557

theorem psd_g2i3 : allPsd 10 B_g2i3 = true := by
  decide +kernel

end B557
