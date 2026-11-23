/- oneshot-557 coefficient-matrix positivity, group 0, interval [1/8, 1/4]:
   all 49 matrices B_g0i1[k] pass the fraction-free Schur check (positive pivots). -/
import D557g0i1
namespace B557

theorem psd_g0i1 : allPsd 8 B_g0i1 = true := by
  decide +kernel

end B557
