import Input3ZeroProfileFTC

open MeasureTheory Filter Set GmOffDiagSym159 Input3Clifford
open scoped Topology Interval Matrix ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace Input3ZeroProfile

abbrev V := Fin 24 → ℂ

def row (P : M24) (k : Fin 24) : V →L[ℝ] ℂ :=
  ((LinearMap.proj k : V →ₗ[ℂ] ℂ).comp (Matrix.toLin' P)).toContinuousLinearMap.restrictScalars ℝ

theorem row_apply (P : M24) (k : Fin 24) (v : V) : row P k v = (P *ᵥ v) k := rfl

theorem right_eigen (a : ℕ) (ha : a=1 ∨ a=2) :
    Ec a * Ac = (a:ℂ) • Ec a ∧ Ec (-(a:ℤ)) * Ac = -(a:ℂ) • Ec (-(a:ℤ)) := by
  have eigen (i : Fin 4) :
      castQ (MWLitModeSpectralResolution856.spectralProjector i) * Ac =
        ((MWLitModeSpectralResolution856.spectralEigenvalue i : ℝ) : ℂ) •
          castQ (MWLitModeSpectralResolution856.spectralProjector i) := by
    change _ * castQ KWXprimeU0.Acoord = _
    rw [← map_mul, (MWLitModeSpectralResolution856.spectral_eigen i).2]
    ext k l
    change ((((MWLitModeSpectralResolution856.spectralEigenvalue i *
      MWLitModeSpectralResolution856.spectralProjector i k l : ℚ) : ℝ) : ℂ)) = _
    push_cast; rfl
  rcases ha with rfl|rfl
  · constructor
    · have e := eigen 0; change Ec 1 * Ac = (((1:ℚ):ℝ):ℂ) • Ec 1 at e; simpa using e
    · have e := eigen 2; change Ec (-1) * Ac = (((-1:ℚ):ℝ):ℂ) • Ec (-1) at e; simpa using e
  · constructor
    · have e := eigen 1; change Ec 2 * Ac = (((2:ℚ):ℝ):ℂ) • Ec 2 at e; simpa using e
    · have e := eigen 3; change Ec (-2) * Ac = (((-2:ℚ):ℝ):ℂ) • Ec (-2) at e; simpa using e

theorem projected_deriv {U G : ℝ → V} {s : ℝ}
    (hd : HasDerivAt U ((s:ℂ)⁻¹ • (G s + Ac *ᵥ U s)) s)
    {b : ℤ} {v : ℂ} (he : Ec b * Ac = v • Ec b) (k : Fin 24) :
    HasDerivAt (fun t => row (Ec b) k (U t))
      ((s:ℂ)⁻¹ * (row (Ec b) k (G s) + v * row (Ec b) k (U s))) s := by
  have h := (row (Ec b) k).hasFDerivAt.comp_hasDerivAt s hd
  simpa only [Function.comp_def,row_apply,Matrix.mulVec_smul,Matrix.mulVec_add,
    Matrix.mulVec_mulVec,he,Matrix.smul_mulVec_assoc,Pi.smul_apply,Pi.add_apply,smul_eq_mul] using h

theorem weight_integrable {w : ℝ → ℝ} {G : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (ha : 0 ≤ a) (hb : b ≤ 4) (hw : IntervalIntegrable w volume a b)
    (hm : Measurable w) (hG : Measurable G) {M : ℝ} (hM : ∀ s ∈ Ioo (0:ℝ) 4, ‖G s‖ ≤ M)
    (P : M24) (k : Fin 24) :
    IntervalIntegrable (fun s => (w s : ℂ) * row P k (G s)) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hw
  apply (hi.norm.mul_const (‖row P k‖*M)).mono'
    ((Complex.continuous_ofReal.measurable.comp hm).mul ((row P k).continuous.measurable.comp hG)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=a) (b:=b))] with s hs
  simp only [Function.comp_apply,norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (((row P k).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (hM s ⟨ha.trans_lt hs.1,hs.2.trans_le hb⟩) (norm_nonneg _))) (norm_nonneg _)

end Input3ZeroProfile
