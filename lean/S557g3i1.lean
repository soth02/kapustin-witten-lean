/- oneshot-557 coefficient-matrix positivity, group 3, interval [1/8, 1/4]:
   all 49 matrices B_g3i1[k] pass the fraction-free Schur check (positive pivots). -/
import D557g3i1
namespace B557

theorem psd_g3i1 : allPsd 8 B_g3i1 = true := by
  decide +kernel

end B557
