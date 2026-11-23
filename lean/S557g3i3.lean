/- oneshot-557 coefficient-matrix positivity, group 3, interval [1/2, 1]:
   all 49 matrices B_g3i3[k] pass the fraction-free Schur check (positive pivots). -/
import D557g3i3
namespace B557

theorem psd_g3i3 : allPsd 8 B_g3i3 = true := by
  decide +kernel

end B557
