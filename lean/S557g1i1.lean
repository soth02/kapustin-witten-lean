/- oneshot-557 coefficient-matrix positivity, group 1, interval [1/8, 1/4]:
   all 49 matrices B_g1i1[k] pass the fraction-free Schur check (positive pivots). -/
import D557g1i1
namespace B557

theorem psd_g1i1 : allPsd 10 B_g1i1 = true := by
  decide +kernel

end B557
