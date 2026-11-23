import Input3WeightedRawCompatibility
import Cut443

open Set MeasureTheory KWTargetPerturbation KWMW268 KWOneSided419 CubeOrthogonality1160
open Input3PhysicalKernel (pt pt_height)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3CutEnergy

def collar (k : ℕ) : Set Point := Q0box k ∩ {p | p 3 < 1}

theorem collar_open (k : ℕ) : IsOpen (collar k) :=
  (KWMW268Seam.Q0box_open k).inter (isOpen_lt (continuous_apply 3) continuous_const)

/-- The original energy controls the borderline mass on the lower collar. -/
theorem collar_mass {k : ℕ} {lam : ℝ} (hl : -1 ≤ lam) {u : MState k}
    (hu : u ∈ XlamS1 k lam) :
    IntegrableOn (fun p : Point => p 3 * ‖T268 k u p‖ ^ 2) (collar k) := by
  have hc := (continuous_apply (3:Fin 4)).continuousOn.mul
    ((hu.2.1.continuousOn.mono (inter_subset_left (s:=Q0box k) (t:={p:Point | p 3 < 1}))).norm.pow 2)
  refine ⟨hc.aestronglyMeasurable (collar_open k).measurableSet, ?_⟩
  have hn : 0 ≤ᵐ[volume.restrict (collar k)] (fun p : Point => p 3 * ‖T268 k u p‖ ^ 2) := by
    filter_upwards [ae_restrict_mem (collar_open k).measurableSet] with p hp
    exact mul_nonneg hp.1.2.1.le (sq_nonneg _)
  apply (hasFiniteIntegral_iff_ofReal hn).mpr
  calc
    _ ≤ ∫⁻ p in collar k, ENNReal.ofReal (weightedDensityW rS1 lam (T268 k u) p) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (collar_open k).measurableSet] with p hp
      apply ENNReal.ofReal_le_ofReal
      have hy := hp.1.2.1
      have h1 : p 3 ≤ 1 := hp.2.le
      have H : p 3 ≤ p 3 ^ (-2*lam-1) := by
        nth_rw 1 [←Real.rpow_one (p 3)]
        exact Real.rpow_le_rpow_of_exponent_ge hy h1 (by linarith)
      unfold weightedDensityW scaledJetW
      rw [rS1_lo h1]
      exact mul_le_mul H (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (sq_nonneg _) (Real.rpow_nonneg hy.le _)
    _ ≤ ∫⁻ p in Q0box k, ENNReal.ofReal (weightedDensityW rS1 lam (T268 k u) p) :=
      lintegral_mono_set inter_subset_left
    _ < ⊤ := hu.2.2

private noncomputable abbrev E :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm

private theorem assemble (z : ℝ × (Fin 3 → ℝ)) : E z = pt z.2 z.1 := Fin.insertNth_last' _ _

private theorem collar_preimage (k : ℕ) : E ⁻¹' collar k = Ioo (0:ℝ) 1 ×ˢ Q (a k) := by
  ext z
  change E z ∈ collar k ↔ z.1∈Ioo 0 1 ∧ z.2∈Q (a k)
  rw [assemble]
  simp only [collar,mem_inter_iff,Q0box,mem_setOf_eq,pt_height,pt,Fin.snoc_castSucc,Q,mem_Ioo]
  constructor
  · intro h
    exact ⟨⟨h.1.2.1,h.2⟩,h.1.1⟩
  · intro h
    exact ⟨⟨h.2,h.1.1,show z.1<4 by linarith [h.1.2]⟩,h.1.2⟩

def sliceMass (k : ℕ) (u : MState k) (s : ℝ) : ℝ :=
  ∫ x in Q (a k), ‖T268 k u (pt x s)‖ ^ 2

theorem slice_nonneg (k : ℕ) (u : MState k) (s : ℝ) : 0 ≤ sliceMass k u s :=
  integral_nonneg fun _ => sq_nonneg _

theorem weighted_slice {k : ℕ} {lam : ℝ} (hl : -1 ≤ lam) {u : MState k}
    (hu : u ∈ XlamS1 k lam) : IntegrableOn (fun s : ℝ => s * sliceMass k u s) (Ioo 0 1) := by
  let g (p : Point) := p 3 * ‖T268 k u p‖^2
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm
  have h := (hmp.integrableOn_comp_preimage E.measurableEmbedding).mpr (collar_mass hl hu)
  rw [collar_preimage] at h
  change Integrable (g ∘ E) (((volume:Measure ℝ).prod volume).restrict (Ioo 0 1 ×ˢ Q (a k))) at h
  rw [← Measure.prod_restrict] at h
  have hm := h.integral_prod_left
  simpa only [Function.comp_def,assemble,g,pt_height,integral_const_mul,sliceMass] using hm

/-- Simultaneous in every mode: the same good radii are obtained from the full fibre norm. -/
theorem small_slice {k : ℕ} {lam : ℝ} (hl : -1 ≤ lam) {u : MState k}
    (hu : u ∈ XlamS1 k lam) {h c : ℝ} (hh : 0<h) (hc : 0<c) :
    ∃ s ∈ Ioo 0 (min h 1), s^2 * sliceMass k u s < c := by
  let J := Ioo (0:ℝ) (min h 1)
  have hm : 0 < min h 1 := lt_min hh zero_lt_one
  by_contra! hbad
  have hi := (weighted_slice hl hu).mono_set (Ioo_subset_Ioo le_rfl (min_le_right h 1))
  have hinv : IntegrableOn (fun s : ℝ => s^(-1:ℝ)) J := by
    apply (hi.const_mul c⁻¹).mono' (measurable_id.pow_const (-1:ℝ)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a:=(0:ℝ)) (b:=min h 1))] with s hs
    change ‖s^(-1:ℝ)‖ ≤ _
    rw [Real.rpow_neg_one,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs.1)]
    have H := hbad s hs
    change s⁻¹ ≤ c⁻¹*(s*sliceMass k u s)
    rw [← div_eq_inv_mul,inv_eq_one_div,div_le_div_iff₀ hs.1 hc]
    nlinarith
  exact (by norm_num : ¬ (-1:ℝ)< -1) ((intervalIntegral.integrableOn_Ioo_rpow_iff hm).mp hinv)

end Input3CutEnergy
