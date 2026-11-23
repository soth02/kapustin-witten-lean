import Input1NorthCapacity
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter KWKerRealSourceBindCore717 Input1UpperGraphGeometry1547
open Input1NorthCapArea Input1NorthCutoff Input1StepACutoff
open scoped Topology InnerProductSpace RealInnerProductSpace
namespace Input1NorthCapacityLimit

theorem north_dist_sq (p : Sphere) : dist p north ^ 2 = 2*(1-tau p) := by
  change ‖p.val - northVec‖ ^ 2 = _
  rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp p.property, northVec_norm]
  simp [northVec, EuclideanSpace.inner_single_right, tau]
  ring

theorem cap_inside_nhds {s : Set Sphere} (hs : s ∈ 𝓝 north) :
    ∃ b : ℝ, 0 < b ∧ cap (2*b) ⊆ s := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r^2/8, by positivity, ?_⟩
  intro p hp
  apply hrs
  change dist p north < r
  have h : 1 - 2*(r^2/8) ≤ tau p := hp
  nlinarith [north_dist_sq p, sq_pos_of_pos hr, dist_nonneg (x := p) (y := north)]

theorem cap_of_eventually_bound (g : Sphere → V) (M : ℝ)
    (h : ∀ᶠ p in 𝓝 north, ‖g p‖ ≤ M) :
    ∃ b : ℝ, 0 < b ∧ ∀ p ∈ cap (2*b), ‖g p‖ ≤ M :=
  cap_inside_nhds h

theorem area_north : area {north} = 0 := by
  have hn : diskCoordinates north = 0 := by ext i; fin_cases i <;> rfl
  have h : ({north} : Set Sphere) ⊆ diskCoordinates ⁻¹' ({0} : Set E) := by
    intro p hp
    simpa only [Set.mem_singleton_iff.mp hp, mem_preimage, mem_singleton_iff] using hn
  apply measure_mono_null h
  rw [← Measure.map_apply measurable_diskCoordinates (measurableSet_singleton _),
    Input1OriginalChartArea1559.original_chart_area]
  exact withDensity_absolutelyContinuous _ _ <| Measure.restrict_le_self (s := B) |>.absolutelyContinuous
    (measure_singleton 0)

def outer (N : ℕ) : ℝ := (1/8 : ℝ) / ((N:ℝ)+1)

theorem outer_pos (N : ℕ) : 0 < outer N := by unfold outer; positivity

theorem outer_le (N : ℕ) : outer N ≤ 1/8 := by
  unfold outer
  apply div_le_self (by norm_num)
  linarith [Nat.cast_nonneg (α := ℝ) N]

theorem outer_tendsto : Tendsto outer atTop (𝓝 0) := by
  unfold outer
  simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1/8:ℝ)

theorem northCut_eventually_one {t : ℝ} (ht : t < 1) :
    ∀ᶠ N : ℕ in atTop, northCut (outer N) N t = 1 := by
  filter_upwards [outer_tendsto.eventually (gt_mem_nhds (show 0 < (1-t)/2 by linarith))] with N hN
  exact northCut_one (outer_pos N) N (by linarith)

theorem energy_tendsto (g : Sphere → V)
    (hm : AEStronglyMeasurable (fun p => ‖g p‖^2) area) {b M : ℝ} (hb : 0 < b)
    (hM : ∀ p ∈ cap (2*b), tau p < 1 → ‖g p‖ ≤ M) :
    Tendsto (fun N : ℕ => ∫ p, error (northCut (outer N) N) g p ∂area) atTop (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := Input1NorthCapacity.north_capacity
  have ht : Tendsto (fun N : ℕ => K*M^2/((N:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (K*M^2)
  apply squeeze_zero' (Eventually.of_forall (fun N => integral_nonneg
    (fun p => Input1NorthCapacity.error_nonneg _ _ p))) _ ht
  filter_upwards [outer_tendsto.eventually (gt_mem_nhds hb)] with N hN
  apply hK (outer_pos N) (outer_le N) g hm _ N
  intro p hp hlt
  apply hM p _ hlt
  change 1 - 2*b ≤ tau p
  have h : 1 - 2*outer N ≤ tau p := hp
  linarith

end Input1NorthCapacityLimit
