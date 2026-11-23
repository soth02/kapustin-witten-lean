/- oneshot-557 coefficient-matrix positivity, group 3, interval [0, 1/8]:
   all 49 matrices B_g3i0[k] pass the fraction-free Schur check (positive pivots). -/
import D557g3i0
namespace B557

theorem psd_g3i0 : allPsd 8 B_g3i0 = true := by
  decide +kernel

end B557
