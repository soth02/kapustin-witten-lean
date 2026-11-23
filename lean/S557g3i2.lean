/- oneshot-557 coefficient-matrix positivity, group 3, interval [1/4, 1/2]:
   all 49 matrices B_g3i2[k] pass the fraction-free Schur check (positive pivots). -/
import D557g3i2
namespace B557

theorem psd_g3i2 : allPsd 8 B_g3i2 = true := by
  decide +kernel

end B557
