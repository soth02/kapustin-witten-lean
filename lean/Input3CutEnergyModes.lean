import Input3CutEnergySlices
import Mathlib.MeasureTheory.Function.L2Space
open Set Filter MeasureTheory KWTargetPerturbation KWMW268 KWMW272 KWFmu370 CubeOrthogonality1160
open Input3AllPeriodSeparation (Space Label profile phase_norm finite_cell inside)
open Input3PhysicalKernel (pt)
open Input3OriginalProjectors (band slice_cont)
open Input3SourceModes (coord)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3CutEnergy

theorem modal_bound {k : ℕ} {lam : ℝ} {u : MState k} (hu : u∈KWOneSided419.XlamS1 k lam)
    (l : Fin 24) : ∃ C : ℝ, ∀ s∈band, ∀ n : Label,
      ‖profile k (lift k u) s n l‖ ≤ C * Real.sqrt (sliceMass k u s) := by
  let A := a k
  let μ := volume.restrict (Q A)
  haveI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact finite_cell _⟩
  let z : ℂ := (((2*A)^3 : ℝ)⁻¹ : ℝ)
  refine ⟨‖z‖*‖coord l‖*(∫ _ : Space, (1:ℝ) ∂μ)^(1/2:ℝ),?_⟩
  intro s hs n
  let f (x : Space) := ‖lift k u (pt x s)‖
  have cf : Continuous f := (slice_cont _ hu.1.continuousOn hs).norm
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq cf.aestronglyMeasurable).mpr
    (integrableOn_Q_of_continuous A (cf.pow 2))
  have h1 : MemLp (fun _ : Space => (1:ℝ)) 2 μ := memLp_const _
  have cs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun _ : Space => zero_le_one)) (Filter.Eventually.of_forall (fun x => norm_nonneg (lift k u (pt x s))))
    (by norm_num; exact h1) (by norm_num; exact hf)
  have eq : (∫ x, f x^2 ∂μ) = sliceMass k u s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Q A)] with x hx
    simp only [f,KWC388.lift_eq_T268 k u (inside k hx hs)]
  have CS : ∫ x,f x ∂μ ≤ (∫ _ : Space, (1:ℝ) ∂μ)^(1/2:ℝ)*Real.sqrt (sliceMass k u s) := by
    rw [←eq,Real.sqrt_eq_rpow]
    simpa only [one_mul,Real.one_rpow, ←Real.rpow_natCast, Nat.cast_ofNat, one_div, f] using cs
  change ‖z*(∫ x, phase A (-n) x * coord l (lift k u (pt x s)) ∂μ)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ ‖z‖*(∫ x, ‖coord l‖*f x ∂μ) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply norm_integral_le_of_norm_le ((integrableOn_Q_of_continuous A cf).const_mul _)
      exact Filter.Eventually.of_forall (fun x => by rw [norm_mul,phase_norm (a_pos k),one_mul]; exact (coord l).le_opNorm _)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left CS (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)

/-- The same sequence works for every mode and coordinate. -/
theorem good_radii {k : ℕ} {lam : ℝ} (hl : -1 ≤ lam) {u : MState k}
    (hu : u∈KWOneSided419.XlamS1 k lam) :
    ∃ s : ℕ → ℝ, (∀ j, s j∈Ioo 0 1) ∧ Tendsto s atTop (𝓝[>] 0) ∧
      ∀ n : Label, Tendsto (fun j => ((s j:ℝ):ℂ) • profile k (lift k u) (s j) n) atTop (𝓝 0) := by
  let d (j : ℕ) := 1/((j:ℝ)+1)
  have hd (j : ℕ) : 0<d j := by dsimp [d]; positivity
  have dz : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose s hs hm using fun j => small_slice hl hu (hd j) (hd j)
  have h0 (j : ℕ) := (hs j).1
  have hz : Tendsto s atTop (𝓝 0) := squeeze_zero' (Eventually.of_forall fun j => (h0 j).le)
    (Eventually.of_forall fun j => ((hs j).2.trans_le (min_le_left _ _)).le) dz
  have pos : ∀ j, s j∈Ioo 0 1 := fun j => ⟨h0 j,(hs j).2.trans_le (min_le_right _ _)⟩
  refine ⟨s,pos,tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall h0⟩,?_⟩
  intro n
  apply tendsto_pi_nhds.mpr
  intro l
  obtain ⟨C,hC⟩ := modal_bound hu l
  have hstart : Tendsto (fun j => s j^2*sliceMass k u (s j)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (slice_nonneg ..))
      (Eventually.of_forall fun j => (hm j).le) dz
  have hend : Tendsto (fun j => C*Real.sqrt (s j^2*sliceMass k u (s j))) atTop (𝓝 0) := by
    simpa using (hstart.sqrt.const_mul C)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hend
  apply Eventually.of_forall
  intro j
  change ‖(s j:ℂ)*profile k (lift k u) (s j) n l‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (h0 j),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (h0 j).le]
  have H := hC (s j) ⟨(pos j).1, by linarith [(pos j).2]⟩ n
  exact (mul_le_mul_of_nonneg_left H (h0 j).le).trans_eq (by ring)
end Input3CutEnergy
