/- oneshot-557 coefficient-matrix positivity, group 2, interval [1/8, 1/4]:
   all 49 matrices B_g2i1[k] pass the fraction-free Schur check (positive pivots). -/
import D557g2i1
namespace B557

theorem psd_g2i1 : allPsd 10 B_g2i1 = true := by
  decide +kernel

end B557
