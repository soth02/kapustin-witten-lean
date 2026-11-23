import Block
import Input2FormCertificate555
import Input2B2Identity575
import Input2B2Calculus575
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Input2B2Shifted581

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem b2_shifted_gap (k : ℤ)
    (hpot : ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      (13 / 4 : ℝ) ≤ ((k : ℝ) + 1 / 2) ^ 2 +
          (((k : ℝ) + 2) * b / Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - b ^ 2) / b) ^ 2 -
          ((k : ℝ) + 1 - 1 / b ^ 2) ∧
      (13 / 4 : ℝ) ≤ ((k : ℝ) + 1 / 2) ^ 2 +
          (((k : ℝ) + 3) * b / Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - b ^ 2) / b) ^ 2 +
          ((k : ℝ) + 2 - 1 / b ^ 2))
    (A VH : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2))
    (hA : ∀ (b : ℝ) (y : EuclideanSpace ℂ (Fin 2)), A b y =
      (WithLp.equiv 2 (Fin 2 → ℂ)).symm
        ![-(((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) * y 1), ((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) * y 0])
    (hVH : ∀ (b : ℝ) (x : EuclideanSpace ℂ (Fin 2)), VH b x =
      (WithLp.equiv 2 (Fin 2 → ℂ)).symm
        ![((-((k : ℝ) + 1 / 2) : ℝ) : ℂ) * x 0 +
            (((((k : ℝ) + 3) * b / Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - b ^ 2) / b) : ℝ) : ℂ) * x 1,
          (((((k : ℝ) + 2) * b / Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - b ^ 2) / b) : ℝ) : ℂ) * x 0 +
            ((((k : ℝ) + 1 / 2) : ℝ) : ℂ) * x 1])
    (ψ : ℝ → EuclideanSpace ℂ (Fin 2)) (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Set.Ioo 0 1) :
    (9 / 4 : ℝ) * (∫ b in Set.Ioo (0 : ℝ) 1, ‖ψ b‖ ^ 2) ≤
      ∫ b in Set.Ioo (0 : ℝ) 1, ‖A b (deriv ψ b) + VH b (ψ b)‖ ^ 2 := by
  let a : ℝ := (k : ℝ) + 1/2
  let r := fun b : ℝ => Real.sqrt (1-b^2)
  let w := fun b : ℝ => ((k : ℝ)+2)*b/r b+r b/b
  let z := fun b : ℝ => ((k : ℝ)+3)*b/r b+r b/b
  let d1 := fun b : ℝ => (k : ℝ)+1-1/b^2
  let d2 := fun b : ℝ => -((k : ℝ)+2-1/b^2)
  let d12 := fun b : ℝ => a * (-(b/r b))
  let q1 := fun b : ℝ => ((k : ℝ)+1)*b+1/b
  let q2 := fun b : ℝ => -(((k : ℝ)+2)*b+1/b)
  let S := fun b : ℝ => r b • ContinuousLinearMap.id ℝ E
  let T := fun _ : ℝ => (0 : E →L[ℝ] E)
  let P := fun b : ℝ => mat (a^2+(w b)^2-d1 b) 0 0 (a^2+(z b)^2-d2 b)
  let Q := fun b : ℝ => mat (q1 b) (a*r b) (a*r b) (q2 b)
  let Q' := fun b : ℝ => mat (d1 b) (d12 b) (d12 b) (d2 b)
  obtain ⟨hder, hr, hw, hz, hd1, hd2, hd12⟩ := Input2B2Calculus575.b2_scalar_calculus k
  have hAe : A = fun b => mat 0 (-(r b)) (r b) 0 := by
    funext b; apply ContinuousLinearMap.ext; intro y
    ext i; fin_cases i <;> simp [hA, r]
  have hVe : VH = fun b => mat (-a) (z b) (w b) a := by
    funext b; apply ContinuousLinearMap.ext; intro x
    ext i; fin_cases i <;> simp [hVH, a, w, z, r]
  have hAc : ContinuousOn A (Set.Ioo 0 1) := by
    rw [hAe]; exact mat_cont continuousOn_const hr.neg hr continuousOn_const
  have hVc : ContinuousOn VH (Set.Ioo 0 1) := by
    rw [hVe]; exact mat_cont continuousOn_const hz hw continuousOn_const
  have hSc : ContinuousOn S (Set.Ioo 0 1) := hr.smul continuousOn_const
  have hTc : ContinuousOn T (Set.Ioo 0 1) := continuousOn_const
  have hPc' : ContinuousOn P (Set.Ioo 0 1) :=
    mat_cont ((continuousOn_const.add (hw.pow 2)).sub hd1) continuousOn_const
      continuousOn_const ((continuousOn_const.add (hz.pow 2)).sub hd2.neg)
  have hQ'c : ContinuousOn Q' (Set.Ioo 0 1) := mat_cont hd1 hd12 hd12 hd2.neg
  have hQd : ∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Q (Q' b) b := by
    intro b hb
    obtain ⟨h1,h12,h2⟩ := hder b hb
    exact mat_deriv h1 h12 h12 h2
  have hQs : ∀ (b : ℝ) (x y : E), (⟪Q b x,y⟫_ℂ).re = (⟪x,Q b y⟫_ℂ).re :=
    fun b x y => mat_symm _ _ _ x y
  have hid : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : E,
      ‖A b y + VH b x‖^2 = ‖S b y + T b x‖^2 + (⟪x,P b x⟫_ℂ).re +
        2*(⟪y,Q b x⟫_ℂ).re + (⟪x,Q' b x⟫_ℂ).re := by
    intro b hb x y
    have hb0 := hb.1.ne'
    have hr0 := Input2B2Calculus575.sqrt_one_sub_sq_ne_zero hb
    have hrs : (r b)^2 = 1-b^2 := Real.sq_sqrt (le_of_lt (Input2B2Calculus575.one_sub_sq_pos hb))
    have he1 : q1 b = r b * w b := by
      calc
        q1 b = (((k:ℝ)+2)*b^2+(r b)^2)/b := by
          rw [hrs]; dsimp [q1]; field_simp [hb0]; ring
        _ = r b * w b := by dsimp [w]; field_simp [hb0,hr0]; ring
    have he2 : q2 b = -(r b * z b) := by
      calc
        q2 b = -((((k:ℝ)+3)*b^2+(r b)^2)/b) := by
          rw [hrs]; dsimp [q2]; field_simp [hb0]; ring
        _ = -(r b * z b) := by dsimp [z]; field_simp [hb0,hr0]; ring
    have he12 : d12 b = a * (w b-z b) := by
      dsimp [d12,w,z]; ring
    rw [hAe,hVe]
    simpa only [S,T,P,Q,Q', ContinuousLinearMap.zero_apply, add_zero,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply] using
      mat_identity a (w b) (z b) (r b) (q1 b) (a*r b) (q2 b) (d1 b) (d12 b) (d2 b)
        he1 rfl he2 he12 x y
  have hPc : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x : E,
      (9/4 : ℝ)*‖x‖^2 ≤ (⟪x,P b x⟫_ℂ).re := by
    intro b hb x
    obtain ⟨h1,h2⟩ := hpot b hb
    have h1' : (13/4 : ℝ) ≤ a^2+(w b)^2-d1 b := h1
    have h2' : (13/4 : ℝ) ≤ a^2+(z b)^2-d2 b := by
      change (13/4 : ℝ) ≤ a^2+(z b)^2+((k:ℝ)+2-1/b^2) at h2
      dsimp [d2]
      linarith only [h2]
    rw [Input2B2Identity575.euc2_norm_sq, mat_diag]
    nlinarith [Complex.normSq_nonneg (x 0), Complex.normSq_nonneg (x 1),
      mul_nonneg (sub_nonneg.mpr h1') (Complex.normSq_nonneg (x 0)),
      mul_nonneg (sub_nonneg.mpr h2') (Complex.normSq_nonneg (x 1))]
  exact Input2FormCertificate555.form_certificate A VH S T P Q Q' (9/4)
    hAc hVc hSc hTc hPc' hQ'c hQd hQs hid hPc ψ hψ hψs


end Input2B2Shifted581
