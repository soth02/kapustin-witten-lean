/- oneshot-557 coefficient-matrix positivity, group 1, interval [1/4, 1/2]:
   all 49 matrices B_g1i2[k] pass the fraction-free Schur check (positive pivots). -/
import D557g1i2
namespace B557

theorem psd_g1i2 : allPsd 10 B_g1i2 = true := by
  decide +kernel

end B557
