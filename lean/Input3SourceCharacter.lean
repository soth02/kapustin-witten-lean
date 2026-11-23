import Input3AbsoluteParseval
import Input3LocalPhysicalWeak
import Input3SourceBand

open MeasureTheory Set KWTargetPerturbation
open Input3SeparatedKernel Input3PhysicalKernel CubeOrthogonality1160 Input3SmoothPhysical
open GmOffDiagOverlap159
noncomputable section
namespace Input3SourceModes

def Dcell : Set Tangent := univ.pi (fun _ : Fin 3 => Ico (-3:ℝ) 3)

theorem cube_eq_Dcell : volume.restrict (Q 3) = volume.restrict Dcell := by
  rw [Q_eq,volume_pi]
  exact Measure.restrict_congr_set (Measure.ae_eq_set_pi (fun _ _ => Ioo_ae_eq_Ico))

theorem phase_sub (n : Lattice) (x z : Tangent) :
    phase 3 n (x-z) = phase 3 n x * (starRingEnd ℂ) (phase 3 n z) := by
  rw [Input3LocalFourierL2.phase_neg]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  simp only [phase,Pi.sub_apply,Pi.neg_apply,Int.cast_neg,Complex.ofReal_sub,Complex.ofReal_neg,
    neg_mul,neg_div,mul_sub,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  push_cast
  simp only [Fin.sum_univ_three]
  ring

/-- Source z varies, with the evaluation point x fixed. The positive source character
    is retained at x, with no factor from the volume of the true half-open cell. -/
theorem source_character (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24) (x : Tangent) (m : Lattice) :
    (∫ z in Dcell, phase 3 m z * sourceEntry i y s z k l x) = phase 3 m x * coeff i y s m k l := by
  rw [← cube_eq_Dcell]
  simp_rw [sourceEntry_eq i hy hy4 hs hs4 hne]
  let b (n : Lattice) := coeff i y s n k l
  let f (n : Lattice) (z : Tangent) := phase 3 m z * ((1/216:ℂ) * (phase 3 n (x-z) * b n))
  let u (n : Lattice) := ‖(1/216:ℂ)‖ * ‖b n‖
  have uS : Summable u := (summable_coeff i hy hy4 hs hs4 hne k l).mul_left _
  have hc (n : Lattice) : Continuous (f n) := (continuous_phase 3 m).mul
    (continuous_const.mul (((continuous_phase 3 n).comp (continuous_const.sub continuous_id)).mul continuous_const))
  have hsum := MeasureTheory.hasSum_integral_of_dominated_convergence (μ := volume.restrict (Q 3)) (F := f)
    (f := fun z => phase 3 m z * kernel i y s (x-z) k l) (fun n _ => u n)
    (fun n => (hc n).aestronglyMeasurable) (fun n => Filter.Eventually.of_forall fun z => by
      simp [f,u,norm_mul,← phase_eq,phase_norm])
    (Filter.Eventually.of_forall (fun _ => uS)) (integrableOn_Q_of_continuous 3 continuous_const)
    (Filter.Eventually.of_forall fun z => by simpa only [phase_eq] using
      (entry_series i hy hy4 hs hs4 hne k l (x-z)).mul_left (phase 3 m z))
  have single (n : Lattice) : (∫ z in Q 3, f n z) = if n=m then phase 3 m x * b n else 0 := by
    have eq : f n = fun z => ((1/216:ℂ)*b n*phase 3 n x) * ((starRingEnd ℂ) (phase 3 n z) * phase 3 m z) := by
      funext z
      dsimp only [f]
      rw [phase_sub]
      ring
    rw [eq,integral_const_mul, integral_conj_phase_mul_phase 3 (by norm_num)]
    by_cases hn : n=m
    · subst n; norm_num; ring
    · simp [hn]
  rw [← hsum.tsum_eq]
  simp_rw [single]
  rw [tsum_eq_single m]
  · simp [b]
  · intro n hn; simp [hn]

end Input3SourceModes
