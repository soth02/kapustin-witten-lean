/- oneshot-557 coefficient-matrix positivity, group 1, interval [0, 1/8]:
   all 49 matrices B_g1i0[k] pass the fraction-free Schur check (positive pivots). -/
import D557g1i0
namespace B557

theorem psd_g1i0 : allPsd 10 B_g1i0 = true := by
  decide +kernel

end B557
