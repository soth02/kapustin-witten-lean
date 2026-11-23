import Input2RepresentedAngularGraph336
import Input2ActualGammaL2Isometry998
import Input2AngularFullGamma281
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff ENNReal BigOperators InnerProductSpace Topology
open Filter
namespace Input2RepresentedCoreGamma376

theorem represented_core_gamma376 :
    let sigmaPlus : Measure Sphere3 :=
      (volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}
    let K := Lp CValue 2 sigmaPlus
    let admissible : (Euc3 → CValue) → Prop := fun f =>
      ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}
    let action : (Euc3 → CValue) → Euc3 → CValue := fun h q =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
          (fderiv ℝ h q
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => q j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
          ((q 2)⁻¹ + q 2) ((q 2)⁻¹) (q 0) (q 1) (h q)) - h q
    ∀ (C : Submodule ℂ K)
      (hC : ∀ x : K, x ∈ C ↔
        ∃ f : Euc3 → CValue, admissible f ∧
          ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2 sigmaPlus,
            hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x)
      (B : C →ₗ[ℂ] C)
      (hBeval : ∀ (f : Euc3 → CValue), admissible f →
        ∀ (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2 sigmaPlus)
          (ho : MemLp (fun n : Sphere3 => action f (n : Euc3)) 2 sigmaPlus),
          ∃ hx : hi.toLp (fun n : Sphere3 => f (n : Euc3)) ∈ C,
            (B ⟨hi.toLp (fun n : Sphere3 => f (n : Euc3)), hx⟩ : K) =
              ho.toLp (fun n : Sphere3 => action f (n : Euc3))),
      let G : K ≃ₗᵢ[ℂ] K := Input2ActualGammaL2Isometry998.gammaL2Equiv998
      (∀ x : K, G x ∈ C ↔ x ∈ C) ∧
        (∀ u : C, ∃ hu : G (u : K) ∈ C,
          (B ⟨G (u : K), hu⟩ : K) = -(G (B u : K))) := by
  intro sigmaPlus K admissible action C hC B hBeval G
  have hforward : ∀ x : K, x ∈ C → G x ∈ C := by
    intro x hx
    obtain ⟨f, hf, hi, hix⟩ := (hC x).mp hx
    let g : Euc3 → CValue := fun q =>
      Input2ActualRadialClifford268.radialGamma (fun j => q j) (f q)
    obtain ⟨hg, hsupp⟩ :=
      Input2AngularGammaSmoothSupport275.angular_gamma_smooth_support f hf.1
    have hgadm : admissible g := ⟨hg, by rw [hsupp]; exact hf.2⟩
    have hig : MemLp (fun n : Sphere3 => g (n : Euc3)) 2 sigmaPlus :=
      Input2ActualGammaL2Isometry998.gamma_memLp998 _ hi
    apply (hC (G x)).mpr
    refine ⟨g, hgadm, hig, ?_⟩
    rw [← hix]
    exact (Input2ActualGammaL2Isometry998.gammaL2Fun998_toLp _ hi).symm
  constructor
  · intro x
    constructor
    · intro hx
      have hgg : G (G x) ∈ C := hforward (G x) hx
      have hsq : G (G x) = -x := Input2ActualGammaL2Isometry998.gammaL2Fun998_sq x
      rw [hsq] at hgg
      exact (C.neg_mem_iff).mp hgg
    · exact hforward x
  · intro u
    obtain ⟨f, hf, hi, hiu⟩ := (hC (u : K)).mp u.2
    let g : Euc3 → CValue := fun q =>
      Input2ActualRadialClifford268.radialGamma (fun j => q j) (f q)
    obtain ⟨hg, hsupp⟩ :=
      Input2AngularGammaSmoothSupport275.angular_gamma_smooth_support f hf.1
    have hgadm : admissible g := ⟨hg, by rw [hsupp]; exact hf.2⟩
    have hig : MemLp (fun n : Sphere3 => g (n : Euc3)) 2 sigmaPlus :=
      Input2ActualGammaL2Isometry998.gamma_memLp998 _ hi
    have hof : MemLp (fun n : Sphere3 => action f (n : Euc3)) 2 sigmaPlus :=
      (Input2AngularActionClass332.full_action_class f hf.1 hf.2).1
    have hog : MemLp (fun n : Sphere3 => action g (n : Euc3)) 2 sigmaPlus :=
      (Input2AngularActionClass332.full_action_class g hgadm.1 hgadm.2).1
    have higu : hig.toLp (fun n : Sphere3 => g (n : Euc3)) = G (u : K) := by
      rw [← hiu]
      exact (Input2ActualGammaL2Isometry998.gammaL2Fun998_toLp _ hi).symm
    have hu : G (u : K) ∈ C := hforward (u : K) u.2
    obtain ⟨hxf, hBf⟩ := hBeval f hf hi hof
    obtain ⟨hxg, hBg⟩ := hBeval g hgadm hig hog
    have huf : (⟨hi.toLp (fun n : Sphere3 => f (n : Euc3)), hxf⟩ : C) = u :=
      Subtype.ext hiu
    have hug : (⟨hig.toLp (fun n : Sphere3 => g (n : Euc3)), hxg⟩ : C) =
        ⟨G (u : K), hu⟩ := Subtype.ext higu
    rw [huf] at hBf
    rw [hug] at hBg
    refine ⟨hu, ?_⟩
    rw [hBg, hBf]
    have hgamma : MemLp
        (Input2ActualGammaL2Isometry998.gammaRep998
          (fun n : Sphere3 => action f (n : Euc3))) 2 sigmaPlus :=
      Input2ActualGammaL2Isometry998.gamma_memLp998 _ hof
    have hae : (fun n : Sphere3 => action g (n : Euc3)) =ᵐ[sigmaPlus]
        -(Input2ActualGammaL2Isometry998.gammaRep998
          (fun n : Sphere3 => action f (n : Euc3))) := by
      filter_upwards [ae_restrict_mem Input2AngularActionClass332.measurableSet_pos_height]
        with n hn
      have h := Input2AngularFullGamma281.angular_full_gamma_anticomm f hf.1 n hn
      have hsum : action g (n : Euc3) +
          Input2ActualGammaL2Isometry998.gammaRep998
            (fun n : Sphere3 => action f (n : Euc3)) n = 0 := by
        simpa only [action, g, Input2ActualGammaL2Isometry998.gammaRep998,
          sub_eq_add_neg, add_assoc] using h
      exact eq_neg_of_add_eq_zero_left hsum
    calc
      hog.toLp (fun n : Sphere3 => action g (n : Euc3)) =
          hgamma.neg.toLp (-(Input2ActualGammaL2Isometry998.gammaRep998
            (fun n : Sphere3 => action f (n : Euc3)))) :=
        MemLp.toLp_congr hog hgamma.neg hae
      _ = -(hgamma.toLp (Input2ActualGammaL2Isometry998.gammaRep998
          (fun n : Sphere3 => action f (n : Euc3)))) := MemLp.toLp_neg hgamma
      _ = -(G (hof.toLp (fun n : Sphere3 => action f (n : Euc3)))) :=
        congrArg Neg.neg (Input2ActualGammaL2Isometry998.gammaL2Fun998_toLp _ hof).symm


end Input2RepresentedCoreGamma376
