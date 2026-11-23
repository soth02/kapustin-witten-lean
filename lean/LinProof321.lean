import RowA0321
import RowA1321
import RowA2321
import RowA3321
import RowS0321
import RowS1321
import RowS2321
import RowS3321
import Controls321
/-! Job 306: discharge of the named Prop `PstdLin306` from the row-split lemmas, and the unconditional
(in `PstdLin306`) repaired `Lm` with its SeamProp268 theorem. -/
noncomputable section
namespace KWL0321
open KWTargetPerturbation KWMW268

theorem pstdLin : PstdLin306 := by
  refine ⟨fun v w p hv1 hv2 hw1 hw2 => ?_, fun c v p hv1 hv2 => ?_⟩
  · funext r
    fin_cases r
    · exact Pstd_add_row0 v w p hv1 hv2 hw1 hw2
    · exact Pstd_add_row1 v w p hv1 hv2 hw1 hw2
    · exact Pstd_add_row2 v w p hv1 hv2 hw1 hw2
    · exact Pstd_add_row3 v w p hv1 hv2 hw1 hw2
    · exact Pstd_add_row4 v w p hv1 hv2 hw1 hw2
    · exact Pstd_add_row5 v w p hv1 hv2 hw1 hw2
    · exact Pstd_add_row6 v w p hv1 hv2 hw1 hw2
    · exact Pstd_add_row7 v w p hv1 hv2 hw1 hw2
  · funext r
    fin_cases r
    · exact Pstd_smul_row0 c v p hv1 hv2
    · exact Pstd_smul_row1 c v p hv1 hv2
    · exact Pstd_smul_row2 c v p hv1 hv2
    · exact Pstd_smul_row3 c v p hv1 hv2
    · exact Pstd_smul_row4 c v p hv1 hv2
    · exact Pstd_smul_row5 c v p hv1 hv2
    · exact Pstd_smul_row6 c v p hv1 hv2
    · exact Pstd_smul_row7 c v p hv1 hv2

/-- The repaired `Lm` with linearity discharged. -/
def PhysLm0 (k : ℕ) : MState k →ₗ[ℝ] MSource k := PhysLm pstdLin k

/-- **SeamProp268 at the repaired `Lm`**, only the domain restriction `InCore306` remaining. -/
theorem seam_PhysLm0 (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ)
    (hC : InCore306 k Ω N) : SeamProp268 k (PhysLm0 k) Gm lam Ω N :=
  seam_PhysLm pstdLin k Gm lam Ω N hC

theorem c2_ne_zero0 (k : ℕ) : PhysLm0 k (KWL0321C.uC k) ≠ 0 := KWL0321C.c2_ne_zero pstdLin k

end KWL0321
