import Input1QuotientIntegrability
import Input1NorthCapacity
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter KWKerRealSourceBindCore717 Input1CapExtension Input1StepACutoff
open Input1QuotientIntegrability Input1NorthCutoff
open scoped Topology ContDiff
namespace Input1PuncturedLimit

theorem vanish (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda) (hu : lambda ≤ (3/2 : ℝ))
    (G : Space → V) (hs : ContDiffOn ℝ ∞ G domain)
    (hom : ∀ c : ℝ, 0 < c → ∀ x ∈ domain, G (c • x) = c ^ (-(lambda-1)) • G x)
    (pde : Input1PuncturedEnergy.CartesianEquation G)
    (gint : Integrable (fun p : Sphere => ‖G p.val‖^2) area)
    (hardy : Integrable (fun p : Sphere => ‖(tau p)⁻¹ • G p.val‖^2) area)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (hlim : Tendsto e atTop (𝓝[>] 0))
    (hcap : Tendsto (fun n => ∫ p : Sphere, error (northCut (e n) n) (fun q : Sphere => G q.val) p ∂area) atTop (𝓝 0)) :
    ∀ q ∈ domain, G q = 0 := by
  let l := lambda-1
  let g := fun p : Sphere => G p.val
  let S := {p : Sphere | p.val ∈ domain}
  have hS : IsOpen S := by
    have eq : S = upper ∩ {Input1QuotientIntegrability.north}ᶜ := Set.ext (fun p => by
      constructor
      · intro hp
        exact ⟨hp.1, (domain_iff p hp.1).mp hp⟩
      · intro hp
        exact (domain_iff p hp.1).mpr hp.2)
    rw [eq]
    exact upper_open.inter isClosed_singleton.isOpen_compl
  let f := S.indicator (fun p => ‖g p‖^2)
  let m (n : ℕ) (t : ℝ) := chi (e n) t * northCut (e n) n t
  have mb (n : ℕ) (t : ℝ) : 0 ≤ m n t ∧ m n t ≤ 1 :=
    ⟨mul_nonneg (chi_nonneg _ _) (northCut_bounds _ _ _).1,
      (mul_le_mul (chi_le_one _ _) (northCut_bounds _ _ _).2 (northCut_bounds _ _ _).1 zero_le_one).trans_eq (one_mul _)⟩
  have aeup : ∀ᵐ p ∂area, p ∈ upper := ae_restrict_mem upper_open.measurableSet
  have hz : Tendsto e atTop (𝓝 (0 : ℝ)) := hlim.mono_right nhdsWithin_le_nhds
  have hmass : Tendsto (fun n => ∫ p : Sphere, ‖m n (tau p) • g p‖^2 ∂area) atTop (𝓝 (∫ p, f p ∂area)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖g p‖^2)
    · apply Eventually.of_forall
      intro n
      simp only [norm_smul, mul_pow]
      have cm : Continuous (m n) := (chi_smooth _).continuous.mul (northCut_smooth _ _).continuous
      exact (((cm.comp continuous_tau).norm.pow 2).aestronglyMeasurable).mul gint.aestronglyMeasurable
    · apply Eventually.of_forall
      intro n
      apply ae_of_all area
      intro p
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_smul,Real.norm_eq_abs,abs_of_nonneg (mb n _).1,mul_pow]
      apply mul_le_of_le_one_left (sq_nonneg _)
      nlinarith [mul_nonneg (sub_nonneg.mpr (mb n (tau p)).2) (mb n (tau p)).1,(mb n (tau p)).2]
    · exact gint
    · filter_upwards [aeup] with p hp
      apply tendsto_const_nhds.congr'
      have ht : 0 < tau p := hp
      by_cases h : p ∈ S
      · have hr : 0 < rho p.val := h.2
        rw [rho_on_sphere] at hr
        have ht1 : tau p < 1 := by nlinarith
        filter_upwards [hz.eventually_lt_const (half_pos ht), hz.eventually_lt_const (half_pos (sub_pos.mpr ht1))] with n h1 h2
        simp only [f,Set.indicator_of_mem h,m,chi_one (he n) (by linarith : 2*e n ≤ tau p),
          northCut_one (he n) n (by linarith : 2*e n ≤ 1-tau p),one_mul,one_smul]
      · have eq : p = Input1QuotientIntegrability.north := Classical.byContradiction (fun hn => h ((domain_iff p hp).mpr hn))
        have ht1 : tau p = 1 := by simp [eq,tau,Input1QuotientIntegrability.north,sigma]
        apply Eventually.of_forall
        intro n
        simp only [f,Set.indicator_of_not_mem h,m,northCut_zero (he n) n
          (by rw [ht1, sub_self]; exact (scale_pos (he n) n).le : 1 - tau p ≤ scale (e n) n),mul_zero,zero_smul,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨C,_,hb⟩ := uniform_integral_error
  have hw := ((Input1CollarLimit.hardy_collar_limit _ hardy).comp hlim).const_mul (4*C^2)
  have hchi : Tendsto (fun n => ∫ p, error (chi (e n)) g p ∂area) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg (fun p => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      (fun n => hb (e n) (he n) g hardy)
    simpa only [mul_zero, Function.comp_apply] using hw
  have cmp (n : ℕ) := Input1TwoCutoffs.with_cap l G hs hom pde gint (e n) (scale (e n) n)
    (he n) (scale_pos (he n) n) (northCut (e n) n) (northCut_smooth _ _)
    (fun t => (abs_of_nonneg (northCut_bounds _ _ t).1).le.trans (northCut_bounds _ _ t).2)
    (fun t ht => ⟨northCut_zero (he n) n ht.le,northCut_deriv_zero (he n) n ht⟩)
  have cmpLim := le_of_tendsto_of_tendsto (hmass.const_mul (2-l*(l-1))) ((hchi.add hcap).const_mul 2) (Eventually.of_forall cmp)
  have gap : 5/4 ≤ 2-l*(l-1) := by dsimp [l]; nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 5/2-lambda by linarith)]
  have fnon (p : Sphere) : 0 ≤ f p := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have fzero : ∫ p, f p ∂area = 0 := by
    have hn : 0 ≤ ∫ p, f p ∂area := integral_nonneg (fun p => fnon p)
    apply le_antisymm _ hn
    apply le_of_not_gt
    intro hpos
    have hgt := mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<5/4) gap) hpos
    exact (not_lt_of_ge (by simpa only [add_zero, mul_zero] using cmpLim)) hgt
  have hfae := (integral_eq_zero_iff_of_nonneg (f := f) (fun p => fnon p) (gint.indicator hS.measurableSet)).mp fzero
  have hc : ContinuousOn g S := hs.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hp => hp)
  let Z := {p : Sphere | p ∈ S ∧ g p ≠ 0}
  have ho : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    filter_upwards [hS.mem_nhds hp.1,(hc.continuousAt (hS.mem_nhds hp.1)).eventually_ne hp.2] with a ha hb
    exact ⟨ha,hb⟩
  have hnull : area Z = 0 := by
    apply measure_mono_null _ (ae_iff.mp hfae)
    intro p hp
    change ¬ f p = 0
    simp only [f,Set.indicator_of_mem hp.1]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hp.2)
  have htrace (p : Sphere) (hp : p ∈ S) : g p = 0 := Classical.byContradiction (fun hh =>
    (Input1AreaPositive059.area_pos_of_isOpen Z ho ⟨p,show p ∈ Z from ⟨hp,hh⟩⟩ (fun _ h => h.1.1)).ne' hnull)
  intro q hq
  have hq0 : q ≠ 0 := by intro hh; have ht := hq.1; simp [hh] at ht
  let p : Sphere := ⟨‖q‖⁻¹ • q, by simpa only [Metric.mem_sphere,dist_zero_right] using Input1ConeEquation061.normalized_norm q hq0⟩
  have hp : p ∈ S := ⟨Input1ConeEquation061.normalized_upper q hq.1,
    (rho_smul q ‖q‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hq0))).symm ▸ hq.2⟩
  have hre : ‖q‖ • p.val = q := by
    change ‖q‖ • (‖q‖⁻¹ • q) = q
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq0),one_smul]
  have hh := hom ‖q‖ (norm_pos_iff.mpr hq0) p.val hp
  simpa only [hre,show G p.val = 0 from htrace p hp,smul_zero] using hh

end Input1PuncturedLimit
#print axioms Input1PuncturedLimit.vanish
