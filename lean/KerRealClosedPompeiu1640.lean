import KerRealTwoStrandHeight1639
import StrandCutoff
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealClosedPompeiu1640
theorem pompeiuZero1640 : KWSequential713.PompeiuZero := by
  obtain ⟨η, L, hη, h1, h0, hrange, hd0, _hLnonneg, hderiv⟩ :=
    KerRealStrandCutoff216.strand_cutoff_exists216
  exact KerRealTwoStrandHeight1639.pompeiuZero_of_cutoff1639
    η L hη h1 h0 hrange hd0 (fun t => (hderiv t).2)
end KerRealClosedPompeiu1640
