import Input1TwoCutoffs
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory KWKerRealSourceBindCore717 Input1CapExtension
open scoped Topology ContDiff
namespace Input1QuotientIntegrability

def north : Sphere := ⟨sigma 2, mem_sphere_zero_iff_norm.mpr (by simp [sigma])⟩

theorem domain_iff (p : Sphere) (hp : p ∈ upper) : p.val ∈ domain ↔ p ≠ north := by
  constructor
  · intro h he
    have hpos := h.2
    subst p
    simp [rho,north,sigma] at hpos
  · intro hn
    refine ⟨hp,?_⟩
    rw [rho_on_sphere, ← Input1Case2Quotient.horizontal_sq]
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro h
    have hx : p.val 0 = 0 := by simpa [Input1Case2Quotient.horizontal] using congrArg Complex.re h
    have hy : p.val 1 = 0 := by simpa [Input1Case2Quotient.horizontal] using congrArg Complex.im h
    have hu := Input1Case2Quotient.horizontal_sq p
    rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hu
    have ht : 0 < tau p := hp
    have ht1 : p.val 2 = 1 := (show tau p = 1 by nlinarith)
    apply hn
    apply Subtype.ext
    ext j
    fin_cases j <;> simp [north,sigma,hx,hy,ht1]

/-- Glue a collar estimate, continuity in the punctured middle, and boundedness
near the pole on the original area measure. -/
theorem from_collar (f : Sphere → ℝ) (hm : AEStronglyMeasurable f area)
    (hcoll : IntegrableOn f {p : Sphere | tau p ≤ 1/2} area)
    (hcont : ContinuousOn f {p : Sphere | p.val ∈ domain})
    (hbound : ∃ M : ℝ, ∀ᶠ p in 𝓝 north, ‖f p‖ ≤ M) : Integrable f area := by
  obtain ⟨M,hM⟩ := hbound
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp hM
  let U := Metric.ball north r
  have hiU : IntegrableOn f U area := by
    apply (integrable_const M).mono' hm.restrict
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball : IsOpen U).measurableSet] with p hp
    exact hrb hp
  let K := {p : Sphere | 1/2 ≤ tau p} ∩ Uᶜ
  have hK : IsCompact K := ((isClosed_le continuous_const continuous_tau).inter Metric.isOpen_ball.isClosed_compl).isCompact
  have hsub : K ⊆ {p : Sphere | p.val ∈ domain} := by
    intro p hp
    have hup : p ∈ upper := (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (show 1/2 ≤ tau p from hp.1))
    apply (domain_iff p hup).mpr
    intro h
    exact hp.2 (h ▸ Metric.mem_ball_self hr)
  have hiK : IntegrableOn f K area := (hcont.mono hsub).integrableOn_compact hK
  apply integrableOn_univ.mp
  apply ((hcoll.union hiU).union hiK).mono_set
  intro p _
  by_cases hl : tau p ≤ 1/2
  · exact Or.inl (Or.inl hl)
  by_cases hu : p ∈ U
  · exact Or.inl (Or.inr hu)
  exact Or.inr ⟨le_of_not_ge hl,hu⟩

/-- On the unit sphere the Hardy norm bounds the unweighted mass. -/
theorem mass_of_hardy (g : Sphere → V) (hm : AEStronglyMeasurable (fun p => ‖g p‖^2) area)
    (h : Integrable (fun p => ‖(tau p)⁻¹ • g p‖^2) area) :
    Integrable (fun p => ‖g p‖^2) area := by
  apply h.mono' hm
  filter_upwards [show ∀ᵐ p ∂area, p ∈ upper from ae_restrict_mem upper_open.measurableSet] with p hp
  have ht : 0 < tau p := hp
  have hx := Input1Case2Quotient.horizontal_sq p
  have ht1 : tau p ≤ 1 := by nlinarith [sq_nonneg ‖Input1Case2Quotient.horizontal p.val‖]
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ ht).mpr ht1)) 2

end Input1QuotientIntegrability
#print axioms Input1QuotientIntegrability.from_collar
