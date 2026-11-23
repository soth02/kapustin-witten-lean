import Input2MovingGamma270
import Input2ActualAngularPrincipal268
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.HaarToSphere

set_option autoImplicit false
noncomputable section
namespace Input2ActualGammaL2Isometry998
open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ENNReal

noncomputable def sigmaPlus998 : Measure Sphere3 :=
  (volume : Measure Euc3).toSphere.restrict
    {n : Sphere3 | 0 < (n : Euc3) 2}

abbrev AngularL2998 := Lp CValue 2 sigmaPlus998

noncomputable def gammaRep998 (a : Sphere3 -> CValue) : Sphere3 -> CValue :=
  fun n => Input2ActualRadialClifford268.radialGamma
    (fun j => (n : Euc3) j) (a n)

/-! Pointwise facts on the full unit sphere (accepted969/971 laws). -/

/-- The transformed representative, written through accepted972's real
continuous-linear realization of each actual principal. -/
theorem gammaRep998_eq_sum (a : Sphere3 -> CValue) :
    gammaRep998 a = fun n : Sphere3 => ∑ j : Fin 3,
      (((n : Euc3) j : ℝ) : ℂ) • Input2MovingGamma270.principalCLM j (a n) := rfl

theorem gammaRep998_norm (a : Sphere3 -> CValue) (n : Sphere3) :
    ‖gammaRep998 a n‖ = ‖a n‖ := by
  have h := Input2ActualRadialClifford268.radialGamma_norm_sq (fun j => (n : Euc3) j) (a n)
  beta_reduce at h
  have hs : (∑ j : Fin 3, ((n : Euc3) j) ^ 2) = 1 :=
    Input2ActualAngularPrincipal268.sphere3_sum_sq n
  rw [hs, one_mul] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- Genuine a.e. strong measurability, independent of the norm identity. -/
theorem gammaRep998_aestronglyMeasurable (a : Sphere3 -> CValue)
    (ha : AEStronglyMeasurable a sigmaPlus998) :
    AEStronglyMeasurable (gammaRep998 a) sigmaPlus998 := by
  rw [gammaRep998_eq_sum]
  refine Finset.aestronglyMeasurable_sum Finset.univ (fun j _ => ?_)
  -- The PiLp topology is the product topology (as in Mathlib's `PiLp.proj`).
  have hcoord : Continuous (fun x : Euc3 => x j) := continuous_apply j
  have hc : Continuous (fun n : Sphere3 => (((n : Euc3) j : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hcoord.comp continuous_subtype_val)
  exact hc.aestronglyMeasurable.smul
    ((Input2MovingGamma270.principalCLM j).continuous.comp_aestronglyMeasurable ha)

theorem gammaRep998_congr {a b : Sphere3 -> CValue} (h : a =ᵐ[sigmaPlus998] b) :
    gammaRep998 a =ᵐ[sigmaPlus998] gammaRep998 b := by
  filter_upwards [h] with n hn
  simp only [gammaRep998, hn]

theorem gamma_memLp998 (a : Sphere3 -> CValue)
    (ha : MemLp a 2 sigmaPlus998) :
    MemLp (gammaRep998 a) 2 sigmaPlus998 :=
  ha.congr_norm (gammaRep998_aestronglyMeasurable a ha.1)
    (ae_of_all _ (fun n => (gammaRep998_norm a n).symm))

/-! The canonical multiplier on the angular L2 quotient. -/

/-- Gamma on a class, through its canonical representative `⇑u`. -/
noncomputable def gammaL2Fun998 (u : AngularL2998) : AngularL2998 :=
  (gamma_memLp998 u (Lp.memLp u)).toLp (gammaRep998 u)

theorem coeFn_gammaL2Fun998 (u : AngularL2998) :
    gammaL2Fun998 u =ᵐ[sigmaPlus998] gammaRep998 u :=
  MemLp.coeFn_toLp _

/-- The class formula for EVERY genuine representative. -/
theorem gammaL2Fun998_toLp (a : Sphere3 -> CValue) (ha : MemLp a 2 sigmaPlus998) :
    gammaL2Fun998 (ha.toLp a) = (gamma_memLp998 a ha).toLp (gammaRep998 a) := by
  unfold gammaL2Fun998
  exact MemLp.toLp_congr _ _ (gammaRep998_congr (MemLp.coeFn_toLp ha))

theorem gammaL2Fun998_add (u v : AngularL2998) :
    gammaL2Fun998 (u + v) = gammaL2Fun998 u + gammaL2Fun998 v := by
  apply Lp.ext
  filter_upwards [coeFn_gammaL2Fun998 (u + v), coeFn_gammaL2Fun998 u,
    coeFn_gammaL2Fun998 v, Lp.coeFn_add u v,
    Lp.coeFn_add (gammaL2Fun998 u) (gammaL2Fun998 v)] with n h1 h2 h3 h4 h5
  rw [h5, Pi.add_apply, h1, h2, h3]
  simp only [gammaRep998, h4, Pi.add_apply]
  exact Input2ActualAngularPrincipal268.radialGamma_add _ _ _

theorem gammaL2Fun998_smul (c : ℂ) (u : AngularL2998) :
    gammaL2Fun998 (c • u) = c • gammaL2Fun998 u := by
  apply Lp.ext
  filter_upwards [coeFn_gammaL2Fun998 (c • u), coeFn_gammaL2Fun998 u,
    Lp.coeFn_smul c u, Lp.coeFn_smul c (gammaL2Fun998 u)] with n h1 h2 h3 h4
  rw [h4, Pi.smul_apply, h1, h2]
  simp only [gammaRep998, h3, Pi.smul_apply]
  exact Input2ActualAngularPrincipal268.radialGamma_smul _ _ _

theorem gammaL2Fun998_sq (u : AngularL2998) :
    gammaL2Fun998 (gammaL2Fun998 u) = -u := by
  apply Lp.ext
  filter_upwards [coeFn_gammaL2Fun998 (gammaL2Fun998 u), coeFn_gammaL2Fun998 u,
    Lp.coeFn_neg u] with n h1 h2 h3
  rw [h1, h3, Pi.neg_apply]
  simp only [gammaRep998]
  rw [h2]
  simp only [gammaRep998]
  exact Input2ActualAngularPrincipal268.radialGamma_sq_sphere n (u n)

theorem norm_gammaL2Fun998 (u : AngularL2998) : ‖gammaL2Fun998 u‖ = ‖u‖ := by
  unfold gammaL2Fun998
  rw [Lp.norm_toLp, Lp.norm_def]
  congr 1
  exact eLpNorm_congr_norm_ae (ae_of_all _ (fun n => gammaRep998_norm _ n))

noncomputable def gammaL2Linear998 : AngularL2998 →ₗ[ℂ] AngularL2998 where
  toFun := gammaL2Fun998
  map_add' := gammaL2Fun998_add
  map_smul' := gammaL2Fun998_smul

theorem gammaL2Fun998_neg (u : AngularL2998) :
    gammaL2Fun998 (-u) = -gammaL2Fun998 u :=
  map_neg gammaL2Linear998 u

/-- The complex-linear isometric automorphism, with explicit inverse `-Gamma`. -/
noncomputable def gammaL2Equiv998 : AngularL2998 ≃ₗᵢ[ℂ] AngularL2998 where
  toFun := gammaL2Fun998
  map_add' := gammaL2Fun998_add
  map_smul' := gammaL2Fun998_smul
  invFun := fun u => -gammaL2Fun998 u
  left_inv := fun u => by
    show -gammaL2Fun998 (gammaL2Fun998 u) = u
    rw [gammaL2Fun998_sq, neg_neg]
  right_inv := fun u => by
    show gammaL2Fun998 (-gammaL2Fun998 u) = u
    rw [gammaL2Fun998_neg, gammaL2Fun998_sq, neg_neg]
  norm_map' := norm_gammaL2Fun998

theorem gammaL2Equiv998_apply (u : AngularL2998) :
    gammaL2Equiv998 u = gammaL2Fun998 u := rfl

theorem gammaL2Equiv998_symm_apply (u : AngularL2998) :
    gammaL2Equiv998.symm u = -gammaL2Equiv998 u := rfl

theorem actual_gamma_L2_isometry998 :
    ∃ G : AngularL2998 ≃ₗᵢ[Complex] AngularL2998,
      (∀ (a : Sphere3 -> CValue) (ha : MemLp a 2 sigmaPlus998),
        G (ha.toLp a) = (gamma_memLp998 a ha).toLp (gammaRep998 a)) ∧
      (∀ u : AngularL2998, G (G u) = -u) :=
  ⟨gammaL2Equiv998, fun a ha => gammaL2Fun998_toLp a ha, fun u => gammaL2Fun998_sq u⟩

end Input2ActualGammaL2Isometry998
