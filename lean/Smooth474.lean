import Transfer474
import Geometry454
set_option autoImplicit false
noncomputable section
namespace KWAssembly474
open KWCoordinateLaplacian KWNamed454
open scoped ContDiff

/-! Row 1(b): ContDiffOn 2 of hKnot on the half-space (from ScalarSmooth) and of the quarter
rescale of hKnot on an open set containing the closed Euclidean unit ball. -/

theorem log_term_contDiffAt474 (a c : ℝ) (ha : 0 < a) (p : Point) (hp : 0 < p.2.2) :
    ContDiffAt ℝ 2 (fun q : Point =>
      Real.log (2*a*q.2.2*KWEnergyStepC3AK083N361.Rp c q)) p := by
  have heq : (fun q : Point => Real.log (2*a*q.2.2*KWEnergyStepC3AK083N361.Rp c q)) =
      fun q : Point => Real.log (2*a*q.2.2*Real.sqrt ((q.1 - c)^2 + q.2.1^2 + q.2.2^2)) := by
    funext q
    simp only [KWEnergyStepC3PT392Bridge416.Rp_eq, KWEnergyStepC3PT392Bridge416.Sq]
  rw [heq]
  have hSq : ContDiff ℝ 2 (fun q : Point => (q.1 - c)^2 + q.2.1^2 + q.2.2^2) :=
    (((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_snd.fst.pow 2)).add
      (contDiff_snd.snd.pow 2)
  have hSqpos : 0 < (p.1 - c)^2 + p.2.1^2 + p.2.2^2 := by
    nlinarith [sq_nonneg (p.1 - c), sq_nonneg p.2.1, mul_pos hp hp]
  have hsqrt : ContDiffAt ℝ 2 (fun q : Point => Real.sqrt ((q.1 - c)^2 + q.2.1^2 + q.2.2^2)) p :=
    hSq.contDiffAt.sqrt hSqpos.ne'
  have hin : ContDiffAt ℝ 2 (fun q : Point =>
      2*a*q.2.2*Real.sqrt ((q.1 - c)^2 + q.2.1^2 + q.2.2^2)) p :=
    (contDiffAt_const.mul contDiff_snd.snd.contDiffAt).mul hsqrt
  have hpos : 2*a*p.2.2*Real.sqrt ((p.1 - c)^2 + p.2.1^2 + p.2.2^2) ≠ 0 :=
    (mul_pos (mul_pos (by linarith) hp) (Real.sqrt_pos.mpr hSqpos)).ne'
  exact hin.log hpos

theorem hKnot_contDiffOn474 (d : KWTargetApproximation.Data) (j : Fin 2) (ha : 0 < d.a)
    (hs : KWMinimumTarget.ScalarSmooth d) :
    ContDiffOn ℝ 2 (KWEnergyStepC3PtDiff402.hKnot d j) KWMinimumTarget.scalarHalfSpace := by
  intro p hp
  have h2 : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
    first
      | exact_mod_cast (le_top : ((2 : ℕ∞)) ≤ ⊤)
      | exact WithTop.coe_le_coe.mpr le_top
      | norm_cast
      | simp
  have h1 : ContDiffWithinAt ℝ 2 d.scalar KWMinimumTarget.scalarHalfSpace p :=
    (hs.of_le h2) p hp
  have hl := (log_term_contDiffAt474 d.a (KWTargetApproximation.center d j) ha p hp).contDiffWithinAt
    (s := KWMinimumTarget.scalarHalfSpace)
  unfold KWEnergyStepC3PtDiff402.hKnot
  exact h1.sub hl

-- Row 1(b) in the Defs454.P7Ball regularity form, at the quarter radius y/4.
theorem rescale_hKnot_C2_474 (d : KWTargetApproximation.Data) (j : Fin 2) (ha : 0 < d.a)
    (hs : KWMinimumTarget.ScalarSmooth d) (q : Point) (hy : 0 < q.2.2) :
    ∃ U : Set Point, IsOpen U ∧ {z | enorm z ≤ 1} ⊆ U ∧
      ContDiffOn ℝ 2 (rescale (KWEnergyStepC3PtDiff402.hKnot d j) q (q.2.2/4)) U := by
  refine ⟨{z : Point | 0 < q.2.2 + (q.2.2/4)*z.2.2}, ?_, ?_, ?_⟩
  · exact isOpen_lt continuous_const
      (continuous_const.add (continuous_const.mul continuous_snd.snd))
  · intro z hz
    have h := (abs_le.mp ((height_le_enorm z).trans hz)).1
    show 0 < q.2.2 + (q.2.2/4)*z.2.2
    nlinarith
  · have hA : ContDiff ℝ 2 (fun z : Point =>
        ((q.1 + (q.2.2/4)*z.1, q.2.1 + (q.2.2/4)*z.2.1, q.2.2 + (q.2.2/4)*z.2.2) : Point)) :=
      (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
        ((contDiff_const.add (contDiff_const.mul contDiff_snd.fst)).prodMk
          (contDiff_const.add (contDiff_const.mul contDiff_snd.snd)))
    exact (hKnot_contDiffOn474 d j ha hs).comp hA.contDiffOn (fun z hz => hz)

end KWAssembly474
