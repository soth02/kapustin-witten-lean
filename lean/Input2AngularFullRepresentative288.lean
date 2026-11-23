import Input2AngularReciprocal288
import Input2AngularRegularizedPotential288
import Input2AngularPrincipalSmooth281
import Input2AngularPrincipalSupport280
import Mathlib.Topology.Order.Compact
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946
open scoped ContDiff BigOperators
namespace Input2AngularFullRepresentative288

theorem reSlots_zero : KWPairPrincipal314.reSlots 0 = 0 := by
  funext r k
  simp [KWPairPrincipal314.reSlots]

theorem imSlots_zero : KWPairPrincipal314.imSlots 0 = 0 := by
  funext r k
  simp [KWPairPrincipal314.imSlots]

theorem reconstructedPotential_zero (a b g2 h p q : ℝ) :
    KWA3TransverseSymmetry.reconstructedPotential ![a, b, g2] h p q 0 = 0 := by
  funext r k
  fin_cases r <;> fin_cases k <;>
    simp [Input2ChargeOnePotentialClifford269.pot_closed_row0,
      Input2ChargeOnePotentialClifford269.pot_closed_row1,
      Input2ChargeOnePotentialClifford269.pot_closed_row2,
      Input2ChargeOnePotentialClifford269.pot_closed_row3,
      Input2ChargeOnePotentialClifford269.pot_closed_row4,
      Input2ChargeOnePotentialClifford269.pot_closed_row5,
      Input2ChargeOnePotentialClifford269.pot_closed_row6,
      Input2ChargeOnePotentialClifford269.pot_closed_row7]

theorem complexPot_zero (n : Fin 3 → ℝ) (g2 h p q : ℝ) :
    Input2ChargeOnePotentialClifford269.complexPot n g2 h p q 0 = 0 := by
  unfold Input2ChargeOnePotentialClifford269.complexPot
  rw [reSlots_zero, imSlots_zero, reconstructedPotential_zero,
    Input2ChargeOnePotentialClifford269.model_complexify_zero]

theorem exists_pos_height_margin
    (f : Euc3 → CValue)
    (hK : tsupport (fun omega : Sphere3 => f (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)}) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ omega ∈ tsupport (fun omega : Sphere3 => f (omega : Euc3)),
        delta ≤ (omega : Euc3) (2 : Fin 3) := by
  let K : Set Sphere3 := tsupport (fun omega : Sphere3 => f (omega : Euc3))
  haveI : CompactSpace Sphere3 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc3) 1)
  have hK_compact : IsCompact K := (isClosed_tsupport _).isCompact
  rcases Set.eq_empty_or_nonempty K with hK_empty | hK_ne
  · refine ⟨1, one_pos, fun omega homega => ?_⟩
    change omega ∈ K at homega
    rw [hK_empty] at homega
    exact False.elim homega
  · have hheight_cont : Continuous (fun omega : Sphere3 => (omega : Euc3) (2 : Fin 3)) :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val
    obtain ⟨omega0, homega0_mem, homega0_min⟩ :=
      hK_compact.exists_isMinOn hK_ne hheight_cont.continuousOn
    exact ⟨(omega0 : Euc3) (2 : Fin 3), hK homega0_mem, fun omega homega => homega0_min homega⟩

theorem eq_zero_of_not_mem_tsupport_sphere
    (g : Euc3 → CValue) (omega : Sphere3)
    (h_not_mem : omega ∉ tsupport (fun eta : Sphere3 => g (eta : Euc3))) :
    g (omega : Euc3) = 0 := by
  by_contra hne
  exact h_not_mem (subset_tsupport (fun eta : Sphere3 => g (eta : Euc3)) hne)

theorem angular_principal_eq_zero_of_not_mem_tsupport
    (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f) (omega : Sphere3)
    (h_not_mem : omega ∉ tsupport (fun eta : Sphere3 => f (eta : Euc3))) :
    (∑ j : Fin 3,
      Input2ActualAngularPrincipal268.tangentialC (fun i => (omega : Euc3) i) j
        (fderiv ℝ f (omega : Euc3)
          ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) = 0 := by
  have hdiff : ∀ eta : Sphere3, DifferentiableAt ℝ f (eta : Euc3) :=
    fun eta => (contDiff_infty_iff_fderiv.mp hf).1 (eta : Euc3)
  have hsub := Input2AngularPrincipalSupport280.angular_principal_tsupport_subset f hdiff
  have h_not_mem_L : omega ∉ tsupport (fun eta : Sphere3 =>
      ∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (eta : Euc3) j
          (fderiv ℝ f (eta : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) :=
    fun hL => h_not_mem (hsub hL)
  exact eq_zero_of_not_mem_tsupport_sphere
    (fun q => ∑ j : Fin 3,
      Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
        (fderiv ℝ f q
          ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))))
    omega h_not_mem_L

theorem angular_full_action_representative
    (f : Euc3 → CValue)
    (hf : ContDiff ℝ ∞ f)
    (hK : tsupport (fun omega : Sphere3 => f (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)}) :
    let K : Set Sphere3 := tsupport (fun omega : Sphere3 => f (omega : Euc3))
    let Lf : Euc3 → CValue := fun q =>
      ∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
          (fderiv ℝ f q
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))
    let V : Euc3 → CValue → CValue := fun q =>
      Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
        ((q 2)⁻¹ + q 2) ((q 2)⁻¹) (q 0) (q 1)
    let B0f : Euc3 → CValue := fun q =>
      Lf q - Input2ActualRadialClifford268.radialGamma (fun j => q j) (V q (f q)) - f q
    ∃ H : Euc3 → CValue,
      ContDiff ℝ ∞ H ∧
      tsupport (fun omega : Sphere3 => H (omega : Euc3)) ⊆ K ∧
      ∀ omega : Sphere3, 0 < (omega : Euc3) (2 : Fin 3) →
        H (omega : Euc3) = B0f (omega : Euc3) := by
  intro K Lf V B0f
  obtain ⟨delta, hdelta, hK_delta⟩ := exists_pos_height_margin f hK
  let r : ℝ → ℝ := fun t => Real.smoothTransition (4 * t / delta - 1) / t
  have hr := Input2AngularReciprocal288.smooth_reciprocal_regulator delta hdelta
  rcases hr with ⟨hr_smooth, _hr_zero, hr_inv⟩
  let Vreg : Euc3 → CValue := fun q =>
    Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
      (r (q 2) + q 2) (r (q 2)) (q 0) (q 1) (f q)
  let H : Euc3 → CValue := fun q =>
    Lf q - Input2ActualRadialClifford268.radialGamma (fun j => q j) (Vreg q) - f q
  have hH_zero_off_K : ∀ omega : Sphere3, omega ∉ K → H (omega : Euc3) = 0 := by
    intro omega homega
    have hf0 : f (omega : Euc3) = 0 := eq_zero_of_not_mem_tsupport_sphere f omega homega
    have hLf0 : Lf (omega : Euc3) = 0 :=
      angular_principal_eq_zero_of_not_mem_tsupport f hf omega homega
    have hVreg0 : Vreg (omega : Euc3) = 0 := by
      show Input2ChargeOnePotentialClifford269.complexPot (fun j => (omega : Euc3) j)
        (r ((omega : Euc3) 2) + (omega : Euc3) 2) (r ((omega : Euc3) 2))
        ((omega : Euc3) 0) ((omega : Euc3) 1) (f (omega : Euc3)) = 0
      rw [hf0, complexPot_zero]
    show Lf (omega : Euc3) -
      Input2ActualRadialClifford268.radialGamma (fun j => (omega : Euc3) j) (Vreg (omega : Euc3)) -
      f (omega : Euc3) = 0
    rw [hLf0, hVreg0, Input2ActualAngularPrincipal268.radialGamma_zero, hf0, sub_zero, sub_zero]
  refine ⟨H, ?_, ?_, ?_⟩
  · have hLf_smooth : ContDiff ℝ ∞ Lf :=
      Input2AngularPrincipalSmooth281.angular_principal_contDiff f hf
    have hVreg_smooth : ContDiff ℝ ∞ Vreg :=
      Input2AngularRegularizedPotential288.regularized_potential_contDiff r hr_smooth f hf
    have hGamma_smooth : ContDiff ℝ ∞ (fun q : Euc3 =>
        Input2ActualRadialClifford268.radialGamma (fun j => q j) (Vreg q)) :=
      Input2AngularGammaSmoothSupport275.contDiff_ambient_gamma Vreg hVreg_smooth
    exact (hLf_smooth.sub hGamma_smooth).sub hf
  · refine closure_minimal ?_ (isClosed_tsupport _)
    intro omega homega_supp
    rw [Function.mem_support] at homega_supp
    by_contra homega_not_K
    exact homega_supp (hH_zero_off_K omega homega_not_K)
  · intro omega _homega_pos
    by_cases homega_K : omega ∈ K
    · have hge : delta / 2 ≤ (omega : Euc3) (2 : Fin 3) := by
        have h1 : delta ≤ (omega : Euc3) (2 : Fin 3) := hK_delta omega homega_K
        linarith
      have hrinv : r ((omega : Euc3) (2 : Fin 3)) = ((omega : Euc3) (2 : Fin 3))⁻¹ :=
        hr_inv ((omega : Euc3) (2 : Fin 3)) hge
      have hV_eq : Vreg (omega : Euc3) = V (omega : Euc3) (f (omega : Euc3)) := by
        show Input2ChargeOnePotentialClifford269.complexPot (fun j => (omega : Euc3) j)
          (r ((omega : Euc3) 2) + (omega : Euc3) 2) (r ((omega : Euc3) 2))
          ((omega : Euc3) 0) ((omega : Euc3) 1) (f (omega : Euc3)) =
          Input2ChargeOnePotentialClifford269.complexPot (fun j => (omega : Euc3) j)
          (((omega : Euc3) 2)⁻¹ + (omega : Euc3) 2) (((omega : Euc3) 2)⁻¹)
          ((omega : Euc3) 0) ((omega : Euc3) 1) (f (omega : Euc3))
        rw [hrinv]
      show Lf (omega : Euc3) -
        Input2ActualRadialClifford268.radialGamma (fun j => (omega : Euc3) j) (Vreg (omega : Euc3)) -
        f (omega : Euc3) =
        Lf (omega : Euc3) -
        Input2ActualRadialClifford268.radialGamma (fun j => (omega : Euc3) j)
          (V (omega : Euc3) (f (omega : Euc3))) -
        f (omega : Euc3)
      rw [hV_eq]
    · have hH0 : H (omega : Euc3) = 0 := hH_zero_off_K omega homega_K
      have hf0 : f (omega : Euc3) = 0 := eq_zero_of_not_mem_tsupport_sphere f omega homega_K
      have hLf0 : Lf (omega : Euc3) = 0 :=
        angular_principal_eq_zero_of_not_mem_tsupport f hf omega homega_K
      have hV0 : V (omega : Euc3) (f (omega : Euc3)) = 0 := by
        show Input2ChargeOnePotentialClifford269.complexPot (fun j => (omega : Euc3) j)
          (((omega : Euc3) 2)⁻¹ + (omega : Euc3) 2) (((omega : Euc3) 2)⁻¹)
          ((omega : Euc3) 0) ((omega : Euc3) 1) (f (omega : Euc3)) = 0
        rw [hf0, complexPot_zero]
      have hB0 : B0f (omega : Euc3) = 0 := by
        show Lf (omega : Euc3) -
          Input2ActualRadialClifford268.radialGamma (fun j => (omega : Euc3) j)
            (V (omega : Euc3) (f (omega : Euc3))) -
          f (omega : Euc3) = 0
        rw [hLf0, hV0, Input2ActualAngularPrincipal268.radialGamma_zero, hf0, sub_zero, sub_zero]
      rw [hH0, hB0]

end Input2AngularFullRepresentative288
