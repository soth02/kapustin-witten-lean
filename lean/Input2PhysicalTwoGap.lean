import Input2PhysicalTwoAction

set_option autoImplicit false
noncomputable section
open KWSzaHtail258 KWStaticKWAlgebra KWPairPrincipal314 Input2MeridianAb443 MeasureTheory
open scoped ContDiff
namespace Input2ConeComparison

def embedding : Two →L[ℂ] CValue :=
  (EuclideanSpace.proj 0).smulRight (pair 1 0) + (EuclideanSpace.proj 1).smulRight (pair 0 1)

theorem embedding_apply (z : Two) : embedding z = twoEmbed z := (pair_basis _ _).symm

theorem norm_embedding (z : Two) : ‖twoEmbed z‖^2 = 4*‖z‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp [twoEmbed,pack,twoRows,Fintype.sum_prod_type,Fin.sum_univ_eight,Fin.sum_univ_three,
    Fin.sum_univ_two,norm_mul]
  ring

set_option maxHeartbeats 600000 in
theorem generator_actual (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0,-2*v 2,2*v 1])
    (Ag : (Fin 8 → Vec) → Fin 8 → Vec)
    (hAg : ∀ w, Ag w = ![D' (w 0),D' (w 1)-w 2,D' (w 2)+w 1,D' (w 3),
      D' (w 4),D' (w 5)-w 6,D' (w 6)+w 5,D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = complexify (Ag (reSlots z)) (Ag (imSlots z))) :
    gc = generator := by
  funext z
  rw [hgc,hAg,hAg]
  apply PiLp.ext
  rintro ⟨r,j⟩
  fin_cases r <;> fin_cases j <;> apply Complex.ext <;>
    simp [hD',complexify,reSlots,imSlots,generator,pack,genRows,spin,rows,Complex.mul_re,Complex.mul_im] <;> rfl

def meridian (gc : CValue → CValue) (m : ℤ) (w : ℝ → CValue) (b : ℝ) : CValue :=
  (-rho b) • T (deriv w b) + Input2CoeffExist569.coeffFormula gc m b (w b)

/-- Identification of the differential expression includes the derivative of the
physical field and the original potential. Its integer has the minus-phase convention. -/
theorem physical_jet {ψ : ℝ → Two} (hd : Differentiable ℝ ψ) (m : ℤ)
    (b : ℝ) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    meridian generator m (twoEmbed ∘ ψ) b = twoEmbed (twoAction (-m) ψ b) := by
  have he : twoEmbed = embedding := funext (fun x => (embedding_apply x).symm)
  have hj : deriv (twoEmbed ∘ ψ) b = twoEmbed (deriv ψ b) := by
    rw [he]
    exact ((embedding.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt b (hd b).hasDerivAt).deriv
  have h₀ (u : Two) : twoPotential (-m) b u 0 =
      (-((-m:ℤ):ℂ)-1)*u 0 + ((((-m:ℤ):ℂ)+3)*b/rho b+rho b/b)*u 1 := by
    simp [twoPotential]
  have h₁ (u : Two) : twoPotential (-m) b u 1 =
      ((((-m:ℤ):ℂ)+2)*b/rho b+rho b/b)*u 0 + ((-m:ℤ):ℂ)*u 1 := by
    simp [twoPotential]
  rw [meridian,hj]
  change -(rho b) • principal 0 (principal 2 (twoEmbed (deriv ψ b))) + _ = _
  rw [physical_derivative]
  have hv := coefficient_two (-m) b hb ((ψ b) 0) ((ψ b) 1)
  simp only [neg_neg] at hv
  change pair _ _ + Input2CoeffExist569.coeffFormula generator m b (pair _ _) = _
  rw [hv, ← h₀, ← h₁,pair_add]
  rfl

theorem physical_two_gap (m : ℤ) (ψ : ℝ → Two) (hψ : ContDiff ℝ ∞ ψ)
    (hs : tsupport ψ ⊆ Set.Ioo 0 1) :
    (∫ b in Set.Ioo (0:ℝ) 1, ‖twoEmbed (ψ b)‖^2) ≤
      ∫ b in Set.Ioo (0:ℝ) 1, ‖meridian generator m (twoEmbed ∘ ψ) b‖^2 := by
  have he := two_gap (-m) ψ hψ hs
  have eq : (∫ b in Set.Ioo (0:ℝ) 1, ‖meridian generator m (twoEmbed ∘ ψ) b‖^2) =
      ∫ b in Set.Ioo (0:ℝ) 1, 4*‖twoAction (-m) ψ b‖^2 := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro b hb
    dsimp only
    rw [physical_jet (hψ.differentiable (by simp)) m b hb,norm_embedding]
  simp only [eq,norm_embedding,integral_const_mul]
  linarith

end Input2ConeComparison
#print axioms Input2ConeComparison.physical_two_gap
