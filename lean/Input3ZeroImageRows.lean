import Input3ZeroImageInverse

open MeasureTheory Filter Set GmOffDiagSym159 Input3PhysicalMass Input3SeparatedKernel
open scoped Topology Interval Matrix
set_option autoImplicit false
noncomputable section
namespace Input3ZeroProfile

def symbolAction (i : Fin 5) (y : ℝ) (G : ℝ → V) (s : ℝ) : V :=
  s⁻¹ • ((coeff i y s 0) *ᵥ G s)

/-- All five corrected 920 modal integrals, including the physical normal
identity contact, on the original 24-dimensional zero Fourier mode. -/
theorem all_rows (U G : ℝ → V) (hG : Measurable G)
    (hGB : ∃ M : ℝ, ∀ s ∈ Ioo (0:ℝ) 4, ‖G s‖ ≤ M)
    (hUB : ∃ M : ℝ, ∀ s ∈ Ioo (0:ℝ) 4, ‖U s‖ ≤ M)
    (hd : ∀ s ∈ Ioo (0:ℝ) 4, HasDerivAt U ((s:ℂ)⁻¹ • (G s + Ac *ᵥ U s)) s)
    (h4 : ∀ a : ℕ, a=1 ∨ a=2 → ∀ k : Fin 24, Tendsto (fun s => row (Ec a) k (U s)) (𝓝[<] 4) (𝓝 0))
    {y : ℝ} (hy : 0<y) (hy4 : y<4) (i : Fin 5) (k : Fin 24) :
    IntervalIntegrable (fun s => symbolAction i y G s k) volume 0 4 ∧
    ((if i=4 then G y k else 0) + ∫ s in (0:ℝ)..4, symbolAction i y G s k) =
      (if i=0 then U y k else if i=4 then (y • deriv U y) k else 0) := by
  have hv (l : Fin 24) := value U G hG hGB hUB hd h4 hy hy4 l
  change ∀ l : Fin 24, IntervalIntegrable (fun s => symbolAction 0 y G s l) volume 0 4 ∧
    (∫ s in (0:ℝ)..4, symbolAction 0 y G s l) = U y l at hv
  by_cases hz : i=0
  · subst i; simpa using hv k
  by_cases hn : i=4
  · subst i
    have eq (s : ℝ) : symbolAction 4 y G s k = ∑ l, Ac k l * symbolAction 0 y G s l := by
      have h : coeff 4 y s 0 = Ac * coeff 0 y s 0 := by
        simp [coeff,mult,GmZeroMode212.Hn_zero]
      change s⁻¹ • ((coeff 4 y s 0 *ᵥ G s) k) = (Ac *ᵥ (s⁻¹ • (coeff 0 y s 0 *ᵥ G s))) k
      rw [h,← Matrix.mulVec_mulVec]
      rw [Matrix.mulVec_smul]
      rfl
    let f (l : Fin 24) (s : ℝ) := Ac k l * symbolAction 0 y G s l
    have hi (l : Fin 24) : IntervalIntegrable (f l) volume 0 4 := (hv l).1.const_mul (Ac k l)
    have hs : IntervalIntegrable (fun s => ∑ l, f l s) volume 0 4 :=
      ⟨integrable_finset_sum Finset.univ (fun l _ => (hi l).1),
       integrable_finset_sum Finset.univ (fun l _ => (hi l).2)⟩
    simp_rw [eq]
    refine ⟨hs,?_⟩
    change _ + (∫ s in (0:ℝ)..4, ∑ l, f l s) = _
    rw [intervalIntegral.integral_finset_sum (fun l _ => hi l)]
    dsimp only [f]
    simp_rw [intervalIntegral.integral_const_mul,(hv _).2]
    have hdy := (hd y ⟨hy,hy4⟩).deriv
    simp only [if_true,show ¬ (4:Fin 5)=0 by decide,if_false,hdy,Pi.smul_apply,Complex.real_smul,
      smul_eq_mul,Pi.add_apply]
    rw [← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hy.ne'),one_mul]
    rfl
  · have ht : i=1 ∨ i=2 ∨ i=3 := by omega
    have he (s : ℝ) : symbolAction i y G s = 0 := by
      rcases ht with e|e|e <;> simp [symbolAction,e,coeff,mult,xi]
    simp [he,hz,hn]

end Input3ZeroProfile
