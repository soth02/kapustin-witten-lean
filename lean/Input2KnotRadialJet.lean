import Input2DefectPolarEquation
import Input2ActualAngularPrincipal268
open KWSzaHtail258 KWPairPrincipal314 Input2PolarTensorCore946 Input2ActualRadialClifford268 Input2ActualAngularPrincipal268
open Input2PolarTensorGraphProfiles265
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

noncomputable def axis (j : Fin 3) : Euc3 := (_root_.WithLp.equiv 2 (Fin 3→ℝ)).symm (Pi.single j 1)

theorem radial_decomposition (n : Euc3) : ∑ j : Fin 3, n j • axis j=n := by
  ext k
  rw [Fin.sum_univ_three]
  fin_cases k <;> simp [axis,Pi.single_apply]

noncomputable def angJet (n : Sphere3) (H : CValue→CValue) (v : CValue) (J : Euc3→L[ℝ]CValue) :=
  (∑ j : Fin 3, tangentialC (n:Euc3) j (J (axis j))) - radialGamma (n:Euc3) (H v) - v

noncomputable def tangentialJet (n : Sphere3) (J : Euc3→L[ℝ]CValue) :=
  ∑ j : Fin 3, principal j (J (axis j - (n:Euc3) j • (n:Euc3)))

theorem principal_sub (j : Fin 3) (v w : CValue) :
    principal j (v-w)=principal j v-principal j w := by
  rw [sub_eq_add_neg,KWLeibSmul359.principal_add,←neg_one_smul ℂ w,KWLeibSmul359.principal_smul,neg_one_smul,sub_eq_add_neg]

theorem gamma_sum (n : Euc3) (v : Fin 3→CValue) :
    radialGamma n (∑ j : Fin 3,v j)=∑ j : Fin 3,radialGamma n (v j) := by
  simp only [Fin.sum_univ_three,radialGamma_add]

theorem radial_tangential (n : Sphere3) (J : Euc3→L[ℝ]CValue) :
    radialGamma (n:Euc3) (∑ j : Fin 3,tangentialC (n:Euc3) j (J (axis j)))=tangentialJet n J := by
  have h (j : Fin 3) : radialGamma (n:Euc3) (tangentialC (n:Euc3) j (J (axis j))) =
      principal j (J (axis j)) - ((n:Euc3) j : ℂ) • radialGamma (n:Euc3) (J (axis j)) := by
    have e := neg_radialGamma_tangentialC_sphere n j (J (axis j))
    rw [←neg_neg (radialGamma _ _),e];abel
  have hr : (∑ j : Fin 3,((n:Euc3) j : ℂ) • J (axis j)) = J (n:Euc3) := by
    simp_rw [←real_smul_eq_complex_smul,←J.map_smul]
    rw [←map_sum,radial_decomposition]
  rw [gamma_sum];simp_rw [h]
  rw [Finset.sum_sub_distrib]
  have hG := congrArg (radialGamma (n:Euc3)) hr
  rw [gamma_sum] at hG;simp only [radialGamma_smul] at hG
  rw [hG]
  simp only [tangentialJet,map_sub,map_smul,principal_sub,real_smul_eq_complex_smul,KWLeibSmul359.principal_smul,
    Finset.sum_sub_distrib]
  rfl

/-- Multiplying the true angular operator by the radial Clifford symbol recovers the
ambient tangential derivative, the positive model potential and the radial scaling term. -/
theorem gamma_angJet (n : Sphere3) (H : CValue→CValue) (v : CValue) (J : Euc3→L[ℝ]CValue) :
    radialGamma (n:Euc3) (angJet n H v J)=tangentialJet n J -radialGamma (n:Euc3) v+H v := by
  rw [angJet,radialGamma_sub,radialGamma_sub,radial_tangential,radialGamma_sq_sphere]
  abel

end Input2KnotRecovery
