import Input3UniformCollarPhysical
open scoped BigOperators
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3SourceBand Input3HolderRadial
set_option autoImplicit false
noncomputable section
namespace Input3UniformCollarSlice

noncomputable def width (y s : ℝ) := min 3 (3*max y s)
noncomputable def slice (i : Fin 5) (p : Point) (s : ℝ) :=
  ∫ r in CubeOrthogonality1160.Q (width (p 3) s), ‖physical i p (centered p s r)‖

theorem volume_cube {a : ℝ} (ha : 0<a) :
    volume.real (CubeOrthogonality1160.Q a) = (2*a)^3 := by
  rw [Measure.real,CubeOrthogonality1160.Q_eq,volume_pi,Measure.pi_pi]
  simp only [Real.volume_Ioo,sub_neg_eq_add,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  rw [ENNReal.toReal_ofReal (by linarith)]
  ring

theorem slice_measurable (i : Fin 5) (p : Point) : Measurable (slice i p) := by
  classical
  let A := {z : ℝ × Space | z.2 ∈ CubeOrthogonality1160.Q (width (p 3) z.1)}
  have hw : Continuous (fun z : ℝ × Space => width (p 3) z.1) :=
    continuous_const.min (continuous_const.mul (continuous_const.max continuous_fst))
  have hA : MeasurableSet A := by
    change MeasurableSet {z : ℝ × Space | ∀ j, -width (p 3) z.1 < z.2 j ∧ z.2 j < width (p 3) z.1}
    rw [setOf_forall]
    exact MeasurableSet.iInter (fun j => (measurableSet_lt hw.neg.measurable
      ((continuous_apply j).comp continuous_snd).measurable).inter
      (measurableSet_lt ((continuous_apply j).comp continuous_snd).measurable hw.measurable))
  have hm : Measurable (physical i p) := by
    let S := {q : Point | Guard p q}
    have hc : ContinuousOn (physical i p) S := (Input3PhysicalKernel.continuousOn i).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)
    have h := hc.measurable_piecewise (continuousOn_const (c := (0 : KWFmu370.St →L[ℝ] KWFmu370.St)))
      (guardSection_measurable p)
    convert h using 1
    funext q
    by_cases hq : Guard p q
    · simp [S,piecewise,hq]
    · simp [S,piecewise,hq,offGuard _ _ _ hq]
  have f := ((hm.comp (continuous_centered p).measurable).norm.indicator hA).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure Space))
  convert f.measurable using 1
  funext s
  rw [slice,←integral_indicator (CubeOrthogonality1160.measurableSet_Q _)]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : r ∈ CubeOrthogonality1160.Q (width (p 3) s) <;> simp [A,hr]

theorem slice_nonneg (i : Fin 5) (p : Point) (s : ℝ) : 0≤slice i p s :=
  integral_nonneg fun _ => norm_nonneg _

theorem slice_bound :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (p : Point), p ∈ KWMW272.Slab → ∀ s : ℝ, 0<s → s<4 →
      (2*s≤p 3 ∨ 2*p 3≤s) → slice i p s ≤ C*(min (p 3) s/max (p 3) s) := by
  obtain ⟨C,hC,H⟩ := Input3UniformCollarPhysical.bound
  refine ⟨216*C,by positivity,?_⟩
  intro i p hp s hs hs4 hor
  let M := max (p 3) s
  let t := min (p 3) s/M
  let a := width (p 3) s
  have hM : 0<M := hs.trans_le (le_max_right _ _)
  have ha : 0<a := lt_min (by norm_num) (mul_pos (by norm_num) hM)
  have ht : 0≤t := div_nonneg (le_min hp.1.le hs.le) hM.le
  have hq (r : Space) : centered p s r ∈ KWMW272.Slab := (pt_slab _ _).2 ⟨hs,hs4⟩
  have hqh (r : Space) : centered p s r 3 = s := pt_height _ _
  have bound (r : Space) : ‖physical i p (centered p s r)‖ ≤ C*t*(M⁻¹)^3 := by
    simpa only [hqh] using H i p (centered p s r) hp (hq r) (by simpa only [hqh] using hor)
  have hne : p 3≠s := by rcases hor with h|h <;> linarith [hp.1,hs]
  have hcont : Continuous (fun r : Space => physical i p (centered p s r)) := by
    apply continuous_iff_continuousOn_univ.mpr
    apply (Input3PhysicalKernel.continuousOn i).comp
      (continuous_const.prodMk ((continuous_centered p).comp (continuous_const.prodMk continuous_id))).continuousOn
    exact fun r _ => ⟨hp,hq r,(guard_iff _ _).2 (Or.inr (by simpa only [hqh] using hne))⟩
  have H' := setIntegral_mono_on (CubeOrthogonality1160.integrableOn_Q_of_continuous a hcont.norm)
    (CubeOrthogonality1160.integrableOn_Q_of_continuous a (continuous_const (y := C*t*(M⁻¹)^3)))
    (CubeOrthogonality1160.measurableSet_Q a) (fun r _ => bound r)
  rw [setIntegral_const,volume_cube ha,smul_eq_mul] at H'
  refine H'.trans ?_
  change (2*a)^3*(C*t*(M⁻¹)^3) ≤ 216*C*t
  calc
    _ ≤ (2*(3*M))^3*(C*t*(M⁻¹)^3) := by gcongr; exact min_le_right _ _
    _ = _ := by field_simp; ring

end Input3UniformCollarSlice
