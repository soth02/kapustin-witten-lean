import PrincipalIBP345

set_option autoImplicit false
set_option pp.fullNames true
noncomputable section
open scoped ContDiff
namespace KWLeibSmul359
open KWSzaHtail258 KWSeamm280 KWHx608 KWHx612 KWPairPrincipal314

theorem principal_add (j : Fin 3) (z w : CValue) :
    principal j (z + w) = principal j z + principal j w := by
  apply PiLp.ext
  intro a
  simp only [KWPrincipalIBP345.principal_apply, PiLp.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem principal_smul (j : Fin 3) (c : ℂ) (z : CValue) :
    principal j (c • z) = c • principal j z := by
  apply PiLp.ext
  intro a
  simp only [KWPrincipalIBP345.principal_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem cast_smul (r : ℝ) (z : CValue) : (r : ℂ) • z = r • z :=
  algebraMap_smul (A := ℂ) r z

theorem test_smul_real (χ : X3 → ℝ) (hχ : ContDiff ℝ ∞ χ) (v : testSpace) :
    Test603 (fun x => ((χ x : ℝ) : ℂ) • v.val x) := by
  have he : (fun x => ((χ x : ℝ) : ℂ) • v.val x) = (fun x => χ x • v.val x) := by
    funext x
    exact cast_smul (χ x) (v.val x)
  rw [he]
  refine ⟨hχ.smul v.property.1,
    HasCompactSupport.smul_left (f := χ) (f' := v.val) v.property.2.1, ?_⟩
  exact (tsupport_smul_subset_right χ v.val).trans v.property.2.2

theorem delta_smul_real (j : Fin 3) (χ : X3 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (v : testSpace) (x : X3) :
    KWPrincipalIBP345.delta j (fun y => ((χ y : ℝ) : ℂ) • v.val y) x =
      ((χ x : ℝ) : ℂ) • KWPrincipalIBP345.delta j v.val x +
      ((fderiv ℝ χ x (Pi.single j 1) : ℝ) : ℂ) • v.val x := by
  let u : testSpace := ⟨_, test_smul_real χ hχ v⟩
  change KWPrincipalIBP345.delta j u.val x = _
  rw [KWPrincipalIBP345.delta_eq_fderiv j u x,
    KWPrincipalIBP345.delta_eq_fderiv j v x]
  change fderiv ℝ (fun y => ((χ y : ℝ) : ℂ) • v.val y) x (Pi.single j 1) = _
  have he : (fun y => ((χ y : ℝ) : ℂ) • v.val y) = (fun y => χ y • v.val y) := by
    funext y
    exact cast_smul (χ y) (v.val y)
  rw [he, cast_smul, cast_smul]
  rw [fderiv_smul (hχ.differentiable (by simp) x)
    (v.property.1.differentiable (by simp) x)]
  rfl
end KWLeibSmul359
