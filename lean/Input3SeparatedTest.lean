import Input3KernelPairing
import GmSeparated258
import GmKernelContinuity251

open MeasureTheory
open scoped BigOperators
open GmOffDiagSym159 GmOffDiagOverlap159 Input3SeparatedKernel
set_option autoImplicit false
noncomputable section
namespace Input3SeparatedTest

abbrev Variables := (ℝ × ℝ) × Tangent

def band (c h : ℝ) : Set (ℝ × ℝ) :=
  {p | c ≤ p.1 ∧ p.1 ≤ 4-c ∧ c ≤ p.2 ∧ p.2 ≤ 4-c ∧ h ≤ |p.1-p.2|}

def region (c h : ℝ) : Set Variables := band c h ×ˢ Set.univ

theorem measurable_region (c h : ℝ) : MeasurableSet (region c h) := by
  have hb : MeasurableSet (band c h) :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_le measurable_const measurable_snd).inter
          ((measurableSet_le measurable_snd measurable_const).inter
            (measurableSet_le measurable_const ((continuous_fst.sub continuous_snd).abs.measurable)))))
  exact hb.prod MeasurableSet.univ

theorem separated {c h : ℝ} (hc : 0 < c) (hh : 0 < h) {p : ℝ × ℝ}
    (hp : p ∈ band c h) : 0 < p.1 ∧ p.1 < 4 ∧ 0 < p.2 ∧ p.2 < 4 ∧ p.1 ≠ p.2 := by
  obtain ⟨hy, hy4, hs, hs4, hd⟩ := hp
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro he; rw [he, sub_self, abs_zero] at hd; linarith

theorem coeff_continuous (i : Fin 5) (n : Lattice) {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    ContinuousOn (fun p : ℝ × ℝ => coeff i p.1 p.2 n) (band c h) := by
  have hpos {p : ℝ × ℝ} (hp : p ∈ band c h) : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨(separated hc hh hp).1, (separated hc hh hp).2.2.1⟩
  have ht := GmDiagPaste255.paste_diag255 (band c h)
    (fun p => mult i (kPlus n p.1 p.2) n p.1)
    (fun p => mult i (kMinus n p.1 p.2) n p.1)
    ((GmKernelContinuity251.mult_kPlus_continuousOn251 i n).mono (fun p hp => hpos hp.1))
    ((GmKernelContinuity251.mult_kMinus_continuousOn251 i n).mono (fun p hp => hpos hp.1))
    (fun p hp he => ((separated hc hh hp).2.2.2.2 he.symm).elim)
  exact ht.congr (fun p _ => apply_ite (fun K : M24 => mult i K n p.1) _ _ _)

theorem test_action (i : Fin 5) (k l : Fin 24) (c h : ℝ) (hc : 0 < c) (hc2 : c < 2)
    (hh : 0 < h) (μ : Measure Variables) (φ : Variables → ℂ)
    (hφ : IntegrableOn φ (region c h) μ) :
    IntegrableOn (fun q => φ q * kernel i q.1.1 q.1.2 q.2 k l) (region c h) μ ∧
      HasSum (fun n : Lattice => (1/216 : ℂ) *
        ∫ q in region c h, φ q * ephase q.2 n * coeff i q.1.1 q.1.2 n k l ∂μ)
        (∫ q in region c h, φ q * kernel i q.1.1 q.1.2 q.2 k l ∂μ) := by
  obtain ⟨D, κ, _, hκ, hB⟩ :=
    GmOffDiagonalValues215.all_lattice_offdiag_rows215 c h hc hc2 hh
  let u (n : Lattice) := ‖(1/216 : ℂ)‖ * (D * Real.exp (-κ * ∑ j : Fin 3, |(n j : ℝ)|))
  let t (n : Lattice) (q : Variables) :=
    (1/216 : ℂ) * (ephase q.2 n * coeff i q.1.1 q.1.2 n k l)
  have hu : Summable u := ((GmVertical252.exp_weight_summable252 κ hκ).mul_left D).mul_left _
  have ht (n : Lattice) (q : Variables) (hq : q ∈ region c h) : ‖t n q‖ ≤ u n := by
    obtain ⟨hy, hy4, hs, hs4, hd⟩ := hq.1
    have hb := (hB i q.1.1 q.1.2 hy hy4 hs hs4 hd n).1
    let X := coeff i q.1.1 q.1.2 n
    have he : ‖X k l‖ ≤ GmAffineEntrySumNorm1301.N X := by
      apply le_trans (Finset.single_le_sum (fun j _ => norm_nonneg (X k j)) (Finset.mem_univ l))
      exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun v _ => norm_nonneg (X j v))) (Finset.mem_univ k)
    simp only [t, u, norm_mul, phase_norm, one_mul]
    exact mul_le_mul_of_nonneg_left (he.trans hb) (norm_nonneg _)
  have hcont (n : Lattice) : ContinuousOn (t n) (region c h) := by
    have hm := (coeff_continuous i n hc hh).comp continuous_fst.continuousOn
      (show Set.MapsTo Prod.fst (region c h) (band c h) from fun p hp => hp.1)
    have he : Continuous (fun q : Variables => ephase q.2 n) :=
      (GmParamFourier251.continuous_ephase251 n).comp continuous_snd
    exact continuousOn_const.mul (he.continuousOn.mul
      ((continuous_apply l).comp_continuousOn ((continuous_apply k).comp_continuousOn hm)))
  have hser (q : Variables) (hq : q ∈ region c h) :
      HasSum (fun n => t n q) (kernel i q.1.1 q.1.2 q.2 k l) := by
    obtain ⟨hy, hy4, hs, hs4, hne⟩ := separated hc hh hq.1
    exact entry_series i hy hy4 hs hs4 hne k l q.2
  have hkernel : ContinuousOn (fun q : Variables => kernel i q.1.1 q.1.2 q.2 k l) (region c h) := by
    exact (continuousOn_tsum hcont hu ht).congr (fun q hq => (hser q hq).tsum_eq.symm)
  have hkb (q : Variables) (hq : q ∈ region c h) :
      ‖kernel i q.1.1 q.1.2 q.2 k l‖ ≤ ∑' n, u n := by
    rw [← (hser q hq).tsum_eq]
    have hs : Summable (fun n => ‖t n q‖) :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ht n q hq) hu
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n => ht n q hq) hu)
  have hset := measurable_region c h
  have hae := ae_restrict_mem (μ := μ) hset
  refine ⟨(hφ.norm.mul_const (∑' n, u n)).mono'
    (hφ.aestronglyMeasurable.mul (hkernel.aestronglyMeasurable hset))
    (hae.mono (fun q hq => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hkb q hq) (norm_nonneg _))), ?_⟩
  have hp := hasSum_integral_of_dominated_convergence (μ := μ.restrict (region c h))
    (F := fun n q => φ q * t n q) (f := fun q => φ q * kernel i q.1.1 q.1.2 q.2 k l)
    (fun n q => ‖φ q‖ * u n)
    (fun n => hφ.aestronglyMeasurable.mul ((hcont n).aestronglyMeasurable hset))
    (fun n => hae.mono fun q hq => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ht n q hq) (norm_nonneg _))
    (Filter.Eventually.of_forall (fun q => hu.mul_left _))
    (by simp_rw [tsum_mul_left]; exact hφ.norm.mul_const _)
    (hae.mono fun q hq => (hser q hq).mul_left _)
  apply hp.congr_fun
  intro n
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun q => by dsimp [t]; ring))

/-- Tangential displacement occupies one physical period cell. The source height
has the density ds/s and the evaluation height has ordinary Lebesgue measure. -/
noncomputable def physicalMeasure : Measure Variables :=
  (volume.prod (volume.withDensity fun s : ℝ => ENNReal.ofReal s⁻¹)).prod
    (volume.restrict (CubeOrthogonality1160.Q 3))

theorem physical_test_action (i : Fin 5) (k l : Fin 24) (c h : ℝ) (hc : 0 < c) (hc2 : c < 2)
    (hh : 0 < h) (φ : Variables → ℂ) (hφ : IntegrableOn φ (region c h) physicalMeasure) :
    IntegrableOn (fun q => φ q * kernel i q.1.1 q.1.2 q.2 k l) (region c h) physicalMeasure ∧
      HasSum (fun n : Lattice => (1/216 : ℂ) *
        ∫ q in region c h, φ q * ephase q.2 n * coeff i q.1.1 q.1.2 n k l ∂physicalMeasure)
        (∫ q in region c h, φ q * kernel i q.1.1 q.1.2 q.2 k l ∂physicalMeasure) :=
  test_action i k l c h hc hc2 hh physicalMeasure φ hφ

end Input3SeparatedTest
