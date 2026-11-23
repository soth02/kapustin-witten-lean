import Input2FrameGeometry
set_option autoImplicit false
noncomputable section
open KWSzaHtail258 KWStaticKWAlgebra KWPairPrincipal314 MeasureTheory Filter
open scoped ContDiff InnerProductSpace Topology
namespace Input2ConeComparison

abbrev band := Set.Ioo (0:ℝ) 1
def BandTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) : Prop :=
  ContDiff ℝ ∞ f ∧ tsupport f ⊆ band

theorem gen_linear :
    (∀ z v : CValue, generator (z+v) = generator z + generator v) ∧
    (∀ (c : ℂ) (z : CValue), generator (c • z) = c • generator z) := by
  let D : Vec → Vec := fun v => ![0,-2*v 2,2*v 1]
  let A : (Fin 8 → Vec) → Fin 8 → Vec := fun w =>
    ![D (w 0),D (w 1)-w 2,D (w 2)+w 1,D (w 3),D (w 4),D (w 5)-w 6,D (w 6)+w 5,D (w 7)]
  let G := fun z : CValue => complexify (A (reSlots z)) (A (imSlots z))
  have h := Input2CoeffPackage522.gc_linear D (fun _ => rfl) A (fun _ => rfl) G (fun _ => rfl)
  rwa [generator_actual D (fun _ => rfl) A (fun _ => rfl) G (fun _ => rfl)] at h

def valueCLM (m : ℤ) (b : ℝ) := Input2CoeffExist569.coeffCLM generator gen_linear.1 gen_linear.2 m b

theorem value_cont (m : ℤ) : ContinuousOn (valueCLM m) band := by
  apply Input2MeridianBContinuous458.meridian_B_continuousOn generator ((m:ℂ)*Complex.I)
    Input2ComplexPotDecomp458.complexPot_param_decomposition
  intro b v
  rfl

theorem mass_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : BandTest f) : IntegrableOn (fun b => ‖f b‖^2) band :=
  (Input2FormCertificate555.integrable_of_continuousOn_of_eq_zero f h.2 _
    (h.1.continuous.norm.pow 2).continuousOn
    (fun b hb => by simp [image_eq_zero_of_nmem_tsupport hb])).integrableOn

theorem meridian_integrable {f : ℝ → CValue} (h : BandTest f) (m : ℤ) :
    IntegrableOn (fun b => ‖meridian generator m f b‖^2) band := by
  have he (b : ℝ) : meridian generator m f b =
      (-rho b) • Input2MeridianAb443.T (deriv f b) + valueCLM m b (f b) := rfl
  apply Integrable.integrableOn
  apply Input2FormCertificate555.integrable_of_continuousOn_of_eq_zero f h.2
  · have hd := h.1.continuous_deriv (by simp)
    have hr : Continuous rho := by unfold rho; fun_prop
    simp only [he]
    exact ((hr.neg.continuousOn.smul (Input2MeridianAb443.T.continuous.comp hd).continuousOn).add
      ((value_cont m).clm_apply h.1.continuous.continuousOn)).norm.pow 2
  · intro b hb
    have h' : deriv f b = 0 := by
      by_contra hh
      exact hb (support_deriv_subset hh)
    simp [he,h',image_eq_zero_of_nmem_tsupport hb]

theorem meridian_add (m : ℤ) {u v : ℝ → CValue} {b : ℝ}
    (hu : DifferentiableAt ℝ u b) (hv : DifferentiableAt ℝ v b) :
    meridian generator m (u+v) b = meridian generator m u b + meridian generator m v b := by
  have hd : deriv (u+v) b = deriv u b + deriv v b := (hu.hasDerivAt.add hv.hasDerivAt).deriv
  simp only [meridian,hd,Pi.add_apply,map_add,smul_add,
    Input2CoeffExist569.coeffFormula_add generator gen_linear.1]
  abel

def Gap (m : ℤ) (u : ℝ → CValue) : Prop :=
  (9/16:ℝ)*(∫ b in band, ‖u b‖^2) ≤ ∫ b in band, ‖meridian generator m u b‖^2

theorem split_mass {f g : ℝ → CValue} (hf : IntegrableOn (fun b => ‖f b‖^2) band)
      (hg : IntegrableOn (fun b => ‖g b‖^2) band) (ho : ∀ b ∈ band, ⟪f b,g b⟫_ℂ=0) :
      (∫ b in band, ‖f b+g b‖^2) = (∫ b in band, ‖f b‖^2)+(∫ b in band, ‖g b‖^2) := by
  rw [←integral_add hf hg]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro b hb
  simpa [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f b) (g b) (ho b hb)

theorem gap_add {u v : ℝ → CValue} (m : ℤ) (hu : BandTest u) (hv : BandTest v)
    (h₁ : ∀ b ∈ band, ⟪u b,v b⟫_ℂ=0)
    (h₂ : ∀ b ∈ band, ⟪meridian generator m u b,meridian generator m v b⟫_ℂ=0)
    (gu : Gap m u) (gv : Gap m v) : Gap m (u+v) := by
  have d (b : ℝ) := meridian_add m (hu.1.differentiable (by simp) b) (hv.1.differentiable (by simp) b)
  unfold Gap at *
  simp only [Pi.add_apply,d]
  rw [split_mass (f:=u) (g:=v) (mass_integrable hu) (mass_integrable hv) h₁,
    split_mass (f:=meridian generator m u) (g:=meridian generator m v) (meridian_integrable hu m) (meridian_integrable hv m) h₂]
  linarith

end Input2ConeComparison
#print axioms Input2ConeComparison.gap_add
