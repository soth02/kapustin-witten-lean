import KerRealSubharmonicCalculus1153
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealSubharmonicCalculus1153
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWTargetApproximation KerRealOddFourCurrent902 KerRealDefectVerticalConstancy1014
open KerRealLiteralReconstruction1106 KWE3HExt146 MeasureTheory
open scoped ContDiff ENNReal Topology

noncomputable def q (d : Data) (f : Field) (k : Fin 2) (z : SpatialPoint) : ℝ :=
  ((weight d z)⁻¹ • psi d f z) k
noncomputable def u (d : Data) (z : SpatialPoint) : ℝ := d.scalar (z 0,z 1,z 2)
noncomputable def g (d : Data) (i : Fin 3) (z : SpatialPoint) : ℝ :=
  KWStaticKWReconstruction.gradient (U d) i (insertTime 0 z)

theorem q_smooth (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hpsi : PairSmooth (psi d f)) (k : Fin 2) : Smooth (q d f k) :=
  (contDiffOn_piLp 2).mp (conjugated_smooth1153 d hs f hpsi) k

theorem u_smooth (d : Data) (hs : KWMinimumTarget.ScalarData d) : Smooth (u d) := by
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => (z 0,z 1,z 2)) :=
    (contDiff_apply ℝ ℝ (0 : Fin 3)).prodMk
      ((contDiff_apply ℝ ℝ (1 : Fin 3)).prodMk (contDiff_apply ℝ ℝ (2 : Fin 3)))
  exact hs.1.comp hc.contDiffOn (fun _ hz => hz)

theorem g_eq_D (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (i : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH) : g d i z = D i (u d) z := by
  unfold g KWStaticKWReconstruction.gradient
  rw [← spatial_derivative_restrict]
  exact (D_eq (u d) (u_smooth d hs) z hz i).symm

theorem g_smooth (d : Data) (hs : KWMinimumTarget.ScalarData d) (i : Fin 3) : Smooth (g d i) := by
  exact (D_smooth (u d) (u_smooth d hs) i).congr (fun z hz => g_eq_D d hs i z hz)

theorem D_weight (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (i : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH) :
    D i (weight d) z = weight d z * g d i z := by
  rw [D_eq _ (weight_contDiffOn1014 d hs) z hz i]
  exact weight_coord d (weight_contDiffOn1014 d hs) z hz i

theorem weight_q (d : Data) (f : Field) (k : Fin 2) (z : SpatialPoint) :
    weight d z * q d f k z = psi d f z k := by
  change weight d z * ((weight d z)⁻¹ * psi d f z k) = _
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (weight_pos d z)), one_mul]

theorem psi_derivative (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hpsi : PairSmooth (psi d f)) (k : Fin 2) (i : Fin 3)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    spatialCoordDeriv (fun p => psi d f p k) z i =
      weight d z * (D i (q d f k) z + g d i z * q d f k z) := by
  have hp : Smooth (fun p => psi d f p k) := (contDiffOn_piLp 2).mp hpsi k
  rw [← D_eq _ hp z hz i,
    D_congr _ _ (fun p _ => (weight_q d f k p).symm) i z hz,
    D_mul _ _ (weight_contDiffOn1014 d hs) (q_smooth d hs f hpsi k) i z hz,
    D_weight d hs i z hz]
  ring

theorem reconstruction_q1153
    (hb : BottomTrace) (hp : PrimitiveFubini) (hz : ZeroVerticalConstant)
    (d : Data) (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) :
    PairSmooth (psi d f) ∧ ∀ z ∈ spatialH,
      co 3 0 f z = (D 0 (q d f 0) z + g d 0 z * q d f 0 z) +
        (D 1 (q d f 1) z + g d 1 z * q d f 1 z) ∧
      co 3 1 f z = (D 1 (q d f 0) z + g d 1 z * q d f 0 z) -
        (D 0 (q d f 1) z + g d 0 z * q d f 1 z) ∧
      co 3 2 f z = D 2 (q d f 0) z + g d 2 z * q d f 0 z ∧
      co 3 3 f z = -(D 2 (q d f 1) z + g d 2 z * q d f 1 z) := by
  have hr := odd4_reconstruct796 hb hp hz d hd hs f hf hE hker
  refine ⟨hr.1, ?_⟩
  intro z hmem
  have ha := (hr.2 z hmem).2.1
  have hb' := (hr.2 z hmem).2.2
  have hc := congrArg (fun v : PairValue => v 0) (hr.2 z hmem).1
  have hd' := congrArg (fun v : PairValue => v 1) (hr.2 z hmem).1
  change spatialCoordDeriv (fun p => psi d f p 0) z 0 +
    spatialCoordDeriv (fun p => psi d f p 1) z 1 = weight d z * co 3 0 f z at ha
  change spatialCoordDeriv (fun p => psi d f p 0) z 1 -
    spatialCoordDeriv (fun p => psi d f p 1) z 0 = weight d z * co 3 1 f z at hb'
  change spatialCoordDeriv (fun p => psi d f p 0) z 2 = weight d z * co 3 2 f z at hc
  change spatialCoordDeriv (fun p => psi d f p 1) z 2 = weight d z * (-co 3 3 f z) at hd'
  rw [psi_derivative d hs f hr.1 0 0 z hmem, psi_derivative d hs f hr.1 1 1 z hmem] at ha
  rw [psi_derivative d hs f hr.1 0 1 z hmem, psi_derivative d hs f hr.1 1 0 z hmem] at hb'
  rw [psi_derivative d hs f hr.1 0 2 z hmem] at hc
  rw [psi_derivative d hs f hr.1 1 2 z hmem] at hd'
  have hw := weight_pos d z
  constructor
  · apply mul_left_cancel₀ (ne_of_gt hw)
    linear_combination -ha
  constructor
  · apply mul_left_cancel₀ (ne_of_gt hw)
    linear_combination -hb'
  constructor
  · exact (mul_left_cancel₀ (ne_of_gt hw) hc).symm
  · apply mul_left_cancel₀ (ne_of_gt hw)
    linear_combination hd'

end KerRealSubharmonicCalculus1153
