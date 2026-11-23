import Input3PhysicalGreenRepresentation
open Set Filter MeasureTheory KWTargetPerturbation KWMW268 KWMW272 KWOneSided419 KWFmu370
open Input3AllPeriodSeparation (Space Label profile phase_norm finite_cell inside)
open Input3PhysicalKernel (pt)
open Input3OriginalProjectors (band slice_cont)
open Input3CutEnergy (sliceMass slice_nonneg)
open Input3SourceModes (coord)
open CubeOrthogonality1160 (Q measurableSet_Q integrableOn_Q_of_continuous)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3LocalGreen

theorem slice_L1 {k : ℕ} {lam : ℝ} {u : MState k} (hu : u∈XlamS1 k lam) :
    ∃ A : ℝ, 0≤A ∧ ∀ s∈band, (∫ x in Q (a k), ‖lift k u (pt x s)‖)≤A*Real.sqrt (sliceMass k u s) := by
  let μ := volume.restrict (Q (a k))
  letI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ];exact finite_cell _⟩
  refine ⟨(∫ _ : Space, (1:ℝ) ∂μ)^(1/2:ℝ),Real.rpow_nonneg (integral_nonneg fun _ => zero_le_one) _,?_⟩
  intro s hs
  let f (x : Space) := ‖lift k u (pt x s)‖
  have cf : Continuous f := (slice_cont _ hu.1.continuousOn hs).norm
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq cf.aestronglyMeasurable).mpr
    (integrableOn_Q_of_continuous (a k) (cf.pow 2))
  have h1 : MemLp (fun _ : Space => (1:ℝ)) 2 μ := memLp_const _
  have cs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun _ : Space => zero_le_one))
    (Filter.Eventually.of_forall (fun x => norm_nonneg (lift k u (pt x s))))
    (by norm_num;exact h1) (by norm_num;exact hf)
  have eq : (∫ x, f x^2 ∂μ) = sliceMass k u s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Q (a k))] with x hx
    simp only [f,KWC388.lift_eq_T268 k u (inside k hx hs)]
  rw [←eq,Real.sqrt_eq_rpow]
  simpa only [one_mul,Real.one_rpow,←Real.rpow_natCast,Nat.cast_ofNat,one_div,f] using cs

theorem good_mass {k : ℕ} {lam : ℝ} {u : MState k} (hl : -1≤lam) (hu : u∈XlamS1 k lam) :
    ∃ s : ℕ→ℝ, (∀ j,s j∈Ioo 0 1) ∧ Tendsto s atTop (𝓝[>] 0) ∧
      Tendsto (fun j => s j*Real.sqrt (sliceMass k u (s j))) atTop (𝓝 0) := by
  let d (j : ℕ) := 1/((j:ℝ)+1)
  have hd (j : ℕ) : 0<d j := by dsimp [d];positivity
  have dz : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose s hs hm using fun j => Input3CutEnergy.small_slice hl hu (hd j) (hd j)
  have pos (j : ℕ) := (hs j).1
  have H (j : ℕ) : s j∈Ioo 0 1 := ⟨pos j,(hs j).2.trans_le (min_le_right _ _)⟩
  have hz : Tendsto s atTop (𝓝 0) := squeeze_zero' (Eventually.of_forall fun _ => (pos _).le)
    (Eventually.of_forall fun j => ((hs j).2.trans_le (min_le_left _ _)).le) dz
  refine ⟨s,H,tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall pos⟩,?_⟩
  have hstart : Tendsto (fun j => s j^2*sliceMass k u (s j)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ => mul_nonneg (sq_nonneg _) (slice_nonneg ..)))
      (Eventually.of_forall fun j => (hm j).le) dz
  simpa only [Real.sqrt_zero,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pos _).le] using hstart.sqrt

theorem profile_bounded_by_mass {k : ℕ} {lam B : ℝ} {u : MState k} (hu : u∈XlamS1 k lam)
    {U : Point→St} (hB : 0≤B) (hb : ∀ p∈Q0box k, ‖U p‖≤B*‖lift k u p‖) (i : Fin 24) :
    ∃ D : ℝ, ∀ s∈band, ∀ n : Label, ‖profile k U s n i‖≤D*Real.sqrt (sliceMass k u s) := by
  obtain ⟨A,_,hA⟩ := slice_L1 hu
  let z := Input3EnergyDivergence.normalization k
  let C := ‖coord i‖*B
  refine ⟨‖z‖*C*A,?_⟩
  intro s hs n
  rw [←Input3ForcedFlux.source_read,norm_mul]
  have cf := (slice_cont _ hu.1.continuousOn hs).norm
  have bnd : ‖∫ x in Q (a k), Input3ForcedFlux.sourceRow k n i U (pt x s)‖≤
      ∫ x in Q (a k), C*‖lift k u (pt x s)‖ := by
    apply norm_integral_le_of_norm_le ((integrableOn_Q_of_continuous (a k) cf).const_mul C)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Q (a k))] with x hx
    rw [Input3ForcedFlux.sourceRow,Input3EnergyDivergence.character,norm_mul,phase_norm (a_pos k),one_mul]
    exact ((coord i).le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hb _ (inside k hx hs)) (norm_nonneg _)).trans_eq (by dsimp [C];ring))
  rw [integral_const_mul] at bnd
  apply (mul_le_mul_of_nonneg_left bnd (norm_nonneg _)).trans
  have H := mul_le_mul_of_nonneg_left (hA _ hs) (mul_nonneg (norm_nonneg z) (mul_nonneg (norm_nonneg (coord i)) hB))
  dsimp only [z,C] at *
  simpa only [mul_assoc] using H

theorem localized_good {k : ℕ} {lam B : ℝ} {u : MState k} (hl : -1≤lam) (hu : u∈XlamS1 k lam)
    {U : Point→St} (hB : 0≤B) (hb : ∀ p∈Q0box k, ‖U p‖≤B*‖lift k u p‖) :
    ∃ s : ℕ→ℝ, (∀ j,s j∈Ioo 0 1) ∧ Tendsto s atTop (𝓝[>] 0) ∧
      ∀ n : Label, Tendsto (fun j => ((s j:ℝ):ℂ) • profile k U (s j) n) atTop (𝓝 0) := by
  obtain ⟨s,hs,hz,hm⟩ := good_mass hl hu
  refine ⟨s,hs,hz,fun n => tendsto_pi_nhds.mpr (fun i => ?_)⟩
  obtain ⟨D,hD⟩ := profile_bounded_by_mass hu hB hb i
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hend : Tendsto (fun j => D*(s j*Real.sqrt (sliceMass k u (s j)))) atTop (𝓝 0) := by simpa using hm.const_mul D
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hend
  apply Eventually.of_forall
  intro j
  change ‖(s j:ℂ)*profile k U (s j) n i‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hs j).1]
  apply (mul_le_mul_of_nonneg_left (hD _ ⟨(hs j).1,by linarith [(hs j).2]⟩ n) (hs j).1.le).trans_eq
  ring

end Input3LocalGreen
