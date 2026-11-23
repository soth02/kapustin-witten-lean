import Input2SepProfileMinus561
import Input2SepProfilePlus561
import Input2PhysicalTwoGap

set_option autoImplicit false
noncomputable section
open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra KWPairPrincipal314 MeasureTheory
open scoped ContDiff BigOperators
namespace Input2BandTransfer

set_option maxHeartbeats 1500000 in
theorem represented_profile (v : ℝ → CValue) (hv : ContDiff ℝ ∞ v)
    (hvs : tsupport v ⊆ Set.Ioo 0 1) {δ : ℝ} (hδ : 0 < δ)
    (hδv : ∀ b ∈ tsupport v, δ ≤ 1 - b ^ 2)
    (Dcs : ℝ → ℝ → Vec → Vec)
    (hDcs : ∀ (c s : ℝ) (v : Vec), Dcs c s v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Grcs : ℝ → ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGrcs : ∀ (c s : ℝ) (w : Fin 8 → Vec), Grcs c s w = ![Dcs c s (w 0),
      Dcs c s (c • w 1 - s • w 2), Dcs c s (s • w 1 + c • w 2), Dcs c s (w 3), Dcs c s (w 4),
      Dcs c s (c • w 5 - s • w 6), Dcs c s (s • w 5 + c • w 6), Dcs c s (w 7)])
    (Wcs : ℝ → ℝ → CValue → CValue)
    (hWcs : ∀ (c s : ℝ) (z : CValue), Wcs c s z = KWPairPrincipal314.complexify
      (Grcs c s (KWPairPrincipal314.reSlots z)) (Grcs c s (KWPairPrincipal314.imSlots z)))
    (m : ℤ)
    (W : ℝ → CValue →L[ℂ] CValue)
    (hW0 : W 0 = ContinuousLinearMap.id ℂ CValue)
    (hWadd : ∀ s t : ℝ, W (s + t) = (W s).comp (W t))
    (hW : ∀ (θ : ℝ) (z : CValue), W θ z = Wcs (Real.cos θ) (Real.sin θ) z)
    (hWc : Continuous W)
    (C : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (L : C →ₗ[ℂ] C)
    (hLeval : ∀ (f : Euc3 → CValue),
      (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) →
      ∀ (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
          ((volume : Measure Euc3).toSphere.restrict
            {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
        (ho : MemLp (fun n : Sphere3 =>
          (∑ j : Fin 3,
            Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
              (fderiv ℝ f (n : Euc3)
                ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
          Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
            (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
              (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0)
              ((n : Euc3) 1) (f (n : Euc3))) - f (n : Euc3)) 2
          ((volume : Measure Euc3).toSphere.restrict
            {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})),
        ∃ hx : hi.toLp (fun n : Sphere3 => f (n : Euc3)) ∈ C,
          (L ⟨hi.toLp (fun n : Sphere3 => f (n : Euc3)), hx⟩ :
            Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) =
          ho.toLp (fun n : Sphere3 =>
            (∑ j : Fin 3,
              Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
                (fderiv ℝ f (n : Euc3)
                  ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
            Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
              (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
                (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0)
                ((n : Euc3) 1) (f (n : Euc3))) - f (n : Euc3))) :
    ∃ (w : C) (Xt Yt : Euc3 → CValue),
      StronglyMeasurable Xt ∧ StronglyMeasurable Yt ∧
      (fun n : Sphere3 => Xt (n : Euc3))
        =ᵐ[(volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}]
        ⇑(w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) ∧
      (fun n : Sphere3 => Yt (n : Euc3))
        =ᵐ[(volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}]
        ⇑(L w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
        Complex.exp (((m : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
          W (-θ) (Xt ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
            ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) =
          v b) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
        Complex.exp (((m : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
          W (-θ) (Yt ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
            ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) =
          Input2ConeComparison.meridian Input2ConeComparison.generator m v b) := by
  let D' : Vec → Vec := fun v => ![0,-2*v 2,2*v 1]
  let Ag : (Fin 8 → Vec) → Fin 8 → Vec := fun w =>
    ![D' (w 0),D' (w 1)-w 2,D' (w 2)+w 1,D' (w 3),D' (w 4),D' (w 5)-w 6,D' (w 6)+w 5,D' (w 7)]
  let gc : CValue → CValue := fun z => complexify (Ag (reSlots z)) (Ag (imSlots z))
  have he := Input2ConeComparison.generator_actual D' (fun _ => rfl) Ag (fun _ => rfl) gc (fun _ => rfl)
  let A := fun b : ℝ => (-Real.sqrt (1-b^2)) •
    ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2))
  obtain ⟨Bf,hB⟩ := Input2CoeffExist569.coeff_exist D' (fun _ => rfl) Ag (fun _ => rfl) gc (fun _ => rfl)
  have action (m : ℤ) (b : ℝ) :
      A b (deriv v b)+Bf m b (v b) = Input2ConeComparison.meridian Input2ConeComparison.generator m v b := by
    rw [hB,he]; rfl
  cases m with
  | ofNat n =>
    obtain ⟨w,X,Y,hX,hY,hw,hy,hvX,hvY⟩ := Input2SepProfileMinus561.sep_profile_minus v hv hvs hδ hδv
      Dcs hDcs Grcs hGrcs Wcs hWcs D' (fun _ => rfl) Ag (fun _ => rfl) gc (fun _ => rfl)
      n ((n:ℂ)*Complex.I) rfl A (Bf (n:ℤ)) (fun _ => rfl)
      (fun b φ => by simpa only [Int.cast_natCast] using hB (n:ℤ) b φ)
      W hW0 hWadd hW hWc C L hLeval
    exact ⟨w,X,Y,hX,hY,hw,hy,hvX,fun b hb θ => (hvY b hb θ).trans (action (n:ℤ) b)⟩
  | negSucc n =>
    let q := n+1
    obtain ⟨w,X,Y,hX,hY,hw,hy,hvX,hvY⟩ := Input2SepProfilePlus561.sep_profile_plus v hv hvs hδ hδv
      Dcs hDcs Grcs hGrcs Wcs hWcs D' (fun _ => rfl) Ag (fun _ => rfl) gc (fun _ => rfl)
      q (-((q:ℂ)*Complex.I)) rfl A (Bf (-(q:ℤ))) (fun _ => rfl)
      (fun b φ => by simpa only [Int.cast_neg,Int.cast_natCast,neg_mul] using hB (-(q:ℤ)) b φ)
      W hW0 hWadd hW hWc C L hLeval
    exact ⟨w,X,Y,hX,hY,hw,hy,hvX,fun b hb θ => (hvY b hb θ).trans (action (-(q:ℤ)) b)⟩

end Input2BandTransfer
