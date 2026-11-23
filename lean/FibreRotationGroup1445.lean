import Input2ChargeOnePotentialClifford269

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269

namespace Input2FibreRotation410


namespace Algebra1445
open KWPairPrincipal314

noncomputable def d {K : Type*} [CommRing K] (c s : K) (v : Fin 3 → K) : Fin 3 → K :=
  ![v 0, (c^2-s^2)*v 1-(2*s*c)*v 2, (2*s*c)*v 1+(c^2-s^2)*v 2]
noncomputable def g {K : Type*} [CommRing K] (c s : K) (w : Fin 8 → Fin 3 → K) : Fin 8 → Fin 3 → K :=
  ![d c s (w 0), d c s (fun k => c*w 1 k-s*w 2 k),
    d c s (fun k => s*w 1 k+c*w 2 k), d c s (w 3), d c s (w 4),
    d c s (fun k => c*w 5 k-s*w 6 k), d c s (fun k => s*w 5 k+c*w 6 k), d c s (w 7)]

theorem g_add {K : Type*} [CommRing K] (c s : K) (v w : Fin 8 → Fin 3 → K) :
    g c s (v+w) = g c s v + g c s w := by
  funext r k
  fin_cases r <;> fin_cases k <;> simp [g,d] <;> ring

theorem g_mul {K : Type*} [CommRing K] (c s a : K) (v : Fin 8 → Fin 3 → K) :
    g c s (fun r k => a*v r k) = fun r k => a*g c s v r k := by
  funext r k
  fin_cases r <;> fin_cases k <;> simp [g,d] <;> ring

theorem g_comp {K : Type*} [CommRing K] (a b c s : K) (v : Fin 8 → Fin 3 → K) :
    g (a*c-b*s) (b*c+a*s) v = g a b (g c s v) := by
  funext r k
  fin_cases r <;> fin_cases k <;> simp [g,d] <;> ring

theorem g_one {K : Type*} [CommRing K] (v : Fin 8 → Fin 3 → K) : g 1 0 v = v := by
  funext r k
  fin_cases r <;> fin_cases k <;> simp [g,d]

noncomputable def cm (t : ℝ) (z : CValue) : CValue :=
  fun rk => g (Real.cos t : ℂ) (Real.sin t : ℂ) (fun r k => z (r,k)) rk.1 rk.2

noncomputable def lm (t : ℝ) : CValue →ₗ[ℂ] CValue where
  toFun := cm t
  map_add' z w := by
    apply PiLp.ext
    intro rk
    exact congrFun (congrFun (g_add (Real.cos t : ℂ) (Real.sin t : ℂ)
      (fun r k => z (r,k)) (fun r k => w (r,k))) rk.1) rk.2
  map_smul' a z := by
    apply PiLp.ext
    intro rk
    exact congrFun (congrFun (g_mul (Real.cos t : ℂ) (Real.sin t : ℂ) a
      (fun r k => z (r,k))) rk.1) rk.2

noncomputable def wm (t : ℝ) : CValue →L[ℂ] CValue := (lm t).toContinuousLinearMap

theorem wm_zero : wm 0 = ContinuousLinearMap.id ℂ CValue := by
  ext z rk
  change g (Real.cos 0 : ℂ) (Real.sin 0 : ℂ) (fun r k => z (r,k)) rk.1 rk.2 = z rk
  simp only [Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, g_one]

theorem wm_add (s t : ℝ) : wm (s+t) = (wm s).comp (wm t) := by
  ext z rk
  change g (Real.cos (s+t) : ℂ) (Real.sin (s+t) : ℂ) (fun r k => z (r,k)) rk.1 rk.2 =
    g (Real.cos s : ℂ) (Real.sin s : ℂ)
      (g (Real.cos t : ℂ) (Real.sin t : ℂ) (fun r k => z (r,k))) rk.1 rk.2
  simp only [Real.cos_add, Real.sin_add, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul]
  rw [g_comp]

theorem wm_period (s : ℝ) : wm (s+2*Real.pi) = wm s := by
  ext z rk
  change g (Real.cos (s+2*Real.pi) : ℂ) (Real.sin (s+2*Real.pi) : ℂ)
    (fun r k => z (r,k)) rk.1 rk.2 =
    g (Real.cos s : ℂ) (Real.sin s : ℂ) (fun r k => z (r,k)) rk.1 rk.2
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem cm_literal_row0 (t : ℝ) (z : CValue) (k : Fin 3) :
    cm t z (0,k) = (complexify (g (Real.cos t) (Real.sin t) (reSlots z))
      (g (Real.cos t) (Real.sin t) (imSlots z))) (0,k) := by
  fin_cases k <;> apply Complex.ext <;>
    simp [cm,g,d,complexify,reSlots,imSlots,Complex.mul_re,Complex.mul_im,
      pow_two] <;> ring

theorem cm_literal_row1 (t : ℝ) (z : CValue) (k : Fin 3) :
    cm t z (1,k) = (complexify (g (Real.cos t) (Real.sin t) (reSlots z))
      (g (Real.cos t) (Real.sin t) (imSlots z))) (1,k) := by
  fin_cases k <;> apply Complex.ext <;>
    simp [cm,g,d,complexify,reSlots,imSlots,Complex.mul_re,Complex.mul_im,
      pow_two] <;> ring

theorem cm_literal_row2 (t : ℝ) (z : CValue) (k : Fin 3) :
    cm t z (2,k) = (complexify (g (Real.cos t) (Real.sin t) (reSlots z))
      (g (Real.cos t) (Real.sin t) (imSlots z))) (2,k) := by
  fin_cases k <;> apply Complex.ext <;>
    simp [cm,g,d,complexify,reSlots,imSlots,Complex.mul_re,Complex.mul_im,
      pow_two] <;> ring

theorem cm_literal_row3 (t : ℝ) (z : CValue) (k : Fin 3) :
    cm t z (3,k) = (complexify (g (Real.cos t) (Real.sin t) (reSlots z))
      (g (Real.cos t) (Real.sin t) (imSlots z))) (3,k) := by
  fin_cases k <;> apply Complex.ext <;>
    simp [cm,g,d,complexify,reSlots,imSlots,Complex.mul_re,Complex.mul_im,
      pow_two] <;> ring

theorem cm_literal_row4 (t : ℝ) (z : CValue) (k : Fin 3) :
    cm t z (4,k) = (complexify (g (Real.cos t) (Real.sin t) (reSlots z))
      (g (Real.cos t) (Real.sin t) (imSlots z))) (4,k) := by
  fin_cases k <;> apply Complex.ext <;>
    simp [cm,g,d,complexify,reSlots,imSlots,Complex.mul_re,Complex.mul_im,
      pow_two] <;> ring

theorem cm_literal_row5 (t : ℝ) (z : CValue) (k : Fin 3) :
    cm t z (5,k) = (complexify (g (Real.cos t) (Real.sin t) (reSlots z))
      (g (Real.cos t) (Real.sin t) (imSlots z))) (5,k) := by
  fin_cases k <;> apply Complex.ext <;>
    simp [cm,g,d,complexify,reSlots,imSlots,Complex.mul_re,Complex.mul_im,
      pow_two] <;> ring

theorem cm_literal_row6 (t : ℝ) (z : CValue) (k : Fin 3) :
    cm t z (6,k) = (complexify (g (Real.cos t) (Real.sin t) (reSlots z))
      (g (Real.cos t) (Real.sin t) (imSlots z))) (6,k) := by
  fin_cases k <;> apply Complex.ext <;>
    simp [cm,g,d,complexify,reSlots,imSlots,Complex.mul_re,Complex.mul_im,
      pow_two] <;> ring

theorem cm_literal_row7 (t : ℝ) (z : CValue) (k : Fin 3) :
    cm t z (7,k) = (complexify (g (Real.cos t) (Real.sin t) (reSlots z))
      (g (Real.cos t) (Real.sin t) (imSlots z))) (7,k) := by
  fin_cases k <;> apply Complex.ext <;>
    simp [cm,g,d,complexify,reSlots,imSlots,Complex.mul_re,Complex.mul_im,
      pow_two] <;> ring

theorem cm_literal (t : ℝ) (z : CValue) :
    cm t z = complexify (g (Real.cos t) (Real.sin t) (reSlots z))
      (g (Real.cos t) (Real.sin t) (imSlots z)) := by
  apply PiLp.ext
  intro rk
  rcases rk with ⟨r,k⟩
  fin_cases r
  exacts [cm_literal_row0 t z k, cm_literal_row1 t z k, cm_literal_row2 t z k,
    cm_literal_row3 t z k, cm_literal_row4 t z k, cm_literal_row5 t z k,
    cm_literal_row6 t z k, cm_literal_row7 t z k]
end Algebra1445

theorem fibre_rotation_group
    (Dt : ℝ → Vec → Vec)
    (hDt : ∀ (t : ℝ) (v : Vec), Dt t v = ![v 0,
      (Real.cos t ^ 2 - Real.sin t ^ 2) * v 1 - (2 * Real.sin t * Real.cos t) * v 2,
      (2 * Real.sin t * Real.cos t) * v 1 + (Real.cos t ^ 2 - Real.sin t ^ 2) * v 2])
    (Gt : ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGt : ∀ (t : ℝ) (w : Fin 8 → Vec), Gt t w = ![Dt t (w 0),
      Dt t (Real.cos t • w 1 - Real.sin t • w 2), Dt t (Real.sin t • w 1 + Real.cos t • w 2),
      Dt t (w 3), Dt t (w 4),
      Dt t (Real.cos t • w 5 - Real.sin t • w 6), Dt t (Real.sin t • w 5 + Real.cos t • w 6),
      Dt t (w 7)]) :
    ∃ W : ℝ → CValue →L[ℂ] CValue,
      (∀ (t : ℝ) (z : CValue), W t z = KWPairPrincipal314.complexify
        (Gt t (KWPairPrincipal314.reSlots z)) (Gt t (KWPairPrincipal314.imSlots z))) ∧
      W 0 = ContinuousLinearMap.id ℂ CValue ∧
      (∀ s t : ℝ, W (s + t) = (W s).comp (W t)) ∧
      (∀ s : ℝ, W (s + 2 * Real.pi) = W s) := by
  have hg (t : ℝ) (w : Fin 8 → Vec) :
      Gt t w = Algebra1445.g (Real.cos t) (Real.sin t) w := by
    rw [hGt]
    simp only [hDt, Algebra1445.g, Algebra1445.d]
    rfl
  refine ⟨Algebra1445.wm, ?_, Algebra1445.wm_zero, Algebra1445.wm_add,
    Algebra1445.wm_period⟩
  intro t z
  rw [hg, hg]
  exact Algebra1445.cm_literal t z

end Input2FibreRotation410
