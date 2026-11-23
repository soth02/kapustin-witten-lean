/- oneshot-557 coefficient-matrix positivity, group 0, interval [0, 1/8]:
   all 49 matrices B_g0i0[k] pass the fraction-free Schur check (positive pivots). -/
import D557g0i0
namespace B557

theorem psd_g0i0 : allPsd 8 B_g0i0 = true := by
  decide +kernel

end B557
