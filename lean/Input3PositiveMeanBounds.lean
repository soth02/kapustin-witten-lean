import Input3TranslatePositiveMean
import Input3PositiveMass

open Set Filter MeasureTheory KWTargetPerturbation KWXprimeU1
open KWFprime255
open Input3OriginalProjectors (cell Q band)
open Input3PhysicalKernel (pt pt_height pt_slab)
open Input3FiniteChart (Space)
open KWFmu370 (St)
open CubeOrthogonality1160 (integrableOn_Q_of_continuous)
set_option autoImplicit false
noncomputable section
namespace Input3PositiveApprox

def shifted (p : Point) (r : Space) := pt (r+Input3PeriodicHolder.horiz p) (p 3)
theorem shifted_slab {p : Point} (hp : p∈KWMW272.Slab) (r : Space) : shifted p r∈KWMW272.Slab :=
  (pt_slab _ _).2 hp

theorem shifted_cont (H : Point → St) (hc : ContinuousOn H KWMW272.Slab) (p : Point) (hp : p∈KWMW272.Slab) :
    Continuous (fun r => H (shifted p r)) :=
  (Input3OriginalProjectors.slice_cont H hc hp).comp (continuous_id.add continuous_const)

theorem kernel_recenter (n : ℕ) (H : Point → St) (hc : ContinuousOn H KWMW272.Slab)
    (hp : KWGraph545.PeriodicInterior 0 H) {p : Point} (hs : p∈KWMW272.Slab) :
    mean (kernel n) H p=∫ r in cell,kernel n r • H (shifted p r) :=
  recenter (kernel n) (kernel_laws n).1 (fun r j => by simp only [kernel,peak_periodic])
    (fun r => by simp only [kernel,peak_even]) H hc hp p hs

theorem prob_bound (n : ℕ) (G : Space → St) (hG : Continuous G) (A : ℝ) (h : ∀ r∈cell, ‖G r‖≤A) :
    ‖∫ r in cell,kernel n r • G r‖≤A := by
  have hK := kernel_laws n
  have hi : IntegrableOn (fun r => kernel n r*‖G r‖) cell := integrableOn_Q_of_continuous 3 (hK.1.mul hG.norm)
  have hki : IntegrableOn (kernel n) cell := integrableOn_Q_of_continuous 3 hK.1
  have hm := setIntegral_mono_on hi (hki.mul_const A) cell_open.measurableSet (fun r hr =>
    mul_le_mul_of_nonneg_left (h r hr) (hK.2.1 r))
  rw [integral_mul_const,hK.2.2.1,one_mul] at hm
  have hl := norm_integral_le_integral_norm (μ:=volume.restrict cell) (fun r => kernel n r • G r)
  simp only [norm_smul,Real.norm_eq_abs,fun r => abs_of_nonneg (hK.2.1 r)] at hl
  exact hl.trans hm

theorem mean_bound (n : ℕ) (H : Point → St) (hc : ContinuousOn H KWMW272.Slab)
    (hp : KWGraph545.PeriodicInterior 0 H) {M : ℝ} (hM : 0≤M) (hρ : RhoBound M H) :
    (∀ p∈Q, ‖mean (kernel n) H p‖≤M) ∧
    ∀ p∈Q,∀ q∈Q, dist p q≤p 3/2 →
       ‖mean (kernel n) H p-mean (kernel n) H q‖≤7*M*(dist p q/p 3)^(1/3:ℝ) := by
  constructor
  · intro p hpq
    have hs := Q_sub_slab hpq
    rw [kernel_recenter n H hc hp hs]
    exact prob_bound n _ (shifted_cont H hc p hs) M (fun r _ =>
      KWFprimeBoxSlab265.boxToSlab_holds H M hc hp hρ.1 _ (shifted_slab hs r))
  · intro p hpq q hqq hd
    have hps := Q_sub_slab hpq
    have hqs := Q_sub_slab hqq
    have hi (z : Point) (hz : z∈KWMW272.Slab) : IntegrableOn (fun r => kernel n r • H (shifted z r)) cell :=
      integrableOn_Q_of_continuous 3 ((kernel_laws n).1.smul (shifted_cont H hc z hz))
    rw [kernel_recenter n H hc hp hps,kernel_recenter n H hc hp hqs,←integral_sub (hi p hps) (hi q hqs)]
    simp_rw [←smul_sub]
    apply prob_bound n _ ((shifted_cont H hc p hps).sub (shifted_cont H hc q hqs))
    intro r _
    have he : dist (shifted p r) (shifted q r)=dist p q := translate_dist p q r
    have ht : shifted p r 3=p 3 := pt_height _ _
    simpa only [he,ht] using Input3PeriodicHolder.global_increment hc hp hM hρ
      (shifted_slab hps r) (shifted_slab hqs r) (by rw [ht,he]; exact hd)

theorem norm_of_mean (n : ℕ) (H : Point → St) (hc : ContinuousOn H KWMW272.Slab)
    (hp : KWGraph545.PeriodicInterior 0 H) {M : ℝ} (hM : 0≤M) (hρ : RhoBound M H) :
    NN (mean (kernel n) H) ≤ 8*M := by
  obtain ⟨hv,hh⟩ := mean_bound n H hc hp hM hρ
  have hsupV : sSup (VSet (mean (kernel n) H)) ≤ M := by
    apply csSup_le ⟨0,mem_insert _ _⟩
    rintro r (rfl|⟨p,hp,rfl⟩)
    · exact hM
    · exact hv p hp
  have hsupH : sSup (HSet (mean (kernel n) H)) ≤ 7*M := by
    apply csSup_le ⟨0,mem_insert _ _⟩
    rintro r (rfl|⟨p,hp,q,hq,hd0,hd,rfl⟩)
    · positivity
    · have hpos := Real.rpow_pos_of_pos (div_pos hd0 (pos3 hp)) (1/3:ℝ)
      exact (div_le_iff₀ hpos).mpr (hh p hp q hq hd)
  unfold NN
  linarith only [hsupV,hsupH]

end Input3PositiveApprox
