import Input2OrdinaryCompactRemainderBound158
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
set_option autoImplicit false
open MeasureTheory Set KWSzaHtail258
open scoped BigOperators ENNReal
namespace Input2OrdinaryCompactGaugeLp158

/-! Port of accepted Written 415 (PROOF.md:121-129), bounded-multiplier step, on the compact
restricted measure `volume.restrict K`. The coefficient bound `L` is accepted 792's
`compact_remainder_bound`; measurability of the variable-gauge outputs comes from continuity on
`K ×ˢ univ` (772 phase regularity, 784 joint continuity) through the push-forward of
`x ↦ (x, g x)`. -/

/-- A map continuous on `K ×ˢ univ`, evaluated along an a.e.-strongly measurable field, is
a.e.-strongly measurable for `volume.restrict K`. -/
theorem aesm_on {K : Set (Fin 3 → ℝ)} (hK : MeasurableSet K)
    {F : (Fin 3 → ℝ) × CValue → CValue} (hF : ContinuousOn F (K ×ˢ univ))
    {g : (Fin 3 → ℝ) → CValue} (hg : AEStronglyMeasurable g (volume.restrict K)) :
    AEStronglyMeasurable (fun x => F (x, g x)) (volume.restrict K) := by
  borelize CValue
  have hφ : AEMeasurable (fun x => (x, g x)) (volume.restrict K) :=
    aemeasurable_id.prodMk hg.aemeasurable
  have hS : MeasurableSet (K ×ˢ (univ : Set CValue)) := hK.prod MeasurableSet.univ
  have h1 : AEStronglyMeasurable F
      (((volume.restrict K).map (fun x => (x, g x))).restrict (K ×ˢ univ)) :=
    hF.aestronglyMeasurable hS
  have hmem : ∀ᵐ p ∂((volume.restrict K).map (fun x => (x, g x))), p ∈ K ×ˢ (univ : Set CValue) :=
    (ae_map_iff hφ (p := fun p => p ∈ K ×ˢ (univ : Set CValue)) hS).2
      ((ae_restrict_mem hK).mono fun x hx => ⟨hx, mem_univ _⟩)
  rw [Measure.restrict_eq_self_of_ae_mem hmem] at h1
  exact h1.comp_aemeasurable hφ

theorem compact_gauge_l2
  (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
  (K : Set (Fin 3 → ℝ)) (hK : IsCompact K) :
  let B : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]
  let c : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.Pr d ![0, x 0, x 1, 0] / B x
  let s : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.Pi d ![0, x 0, x 1, 0] / B x
  let R : (Fin 3 → ℝ) → CValue → CValue := fun x =>
    Input2OrdinaryPhaseAlgebra139.Rc (c x) (s x)
  let Ri : (Fin 3 → ℝ) → CValue → CValue := fun x =>
    Input2OrdinaryPhaseAlgebra139.Rc (c x) (-(s x))
  let G : Fin 3 → CValue → CValue := KWPairPrincipal314.principal
  let M : CValue → CValue := fun z =>
    Input2OrdinaryPhaseAlgebra139.Cm 0
      (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) z
  let X : (Fin 3 → ℝ) → Fin 3 → CValue → CValue := fun x j z =>
    Ri x (fderiv ℝ (fun p : Fin 3 → ℝ => R p z) x (Pi.single j 1))
  let WN : (Fin 3 → ℝ) → CValue → CValue := fun x z =>
    (∑ j : Fin 3, G j (X x j z)) +
      Ri x (KWPairConsumer330.potential d x (R x z)) -
      (x 2)⁻¹ • M z
  let muK : Measure (Fin 3 → ℝ) := volume.restrict K
  (∀ x ∈ K, 0 < B x ∧ 0 < x 2) →
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ f g : (Fin 3 → ℝ) → CValue, MemLp f 2 muK → MemLp g 2 muK →
        MemLp (fun x => Ri x (f x)) 2 muK ∧
        MemLp (fun x => Ri x (g x) - WN x (Ri x (f x))) 2 muK ∧
        eLpNorm (fun x => Ri x (f x)) 2 muK = eLpNorm f 2 muK) ∧
      (∀ f g f' g' : (Fin 3 → ℝ) → CValue,
        MemLp f 2 muK → MemLp g 2 muK → MemLp f' 2 muK → MemLp g' 2 muK →
        eLpNorm (fun x => Ri x (f x) - Ri x (f' x)) 2 muK =
          eLpNorm (fun x => f x - f' x) 2 muK ∧
        eLpNorm (fun x =>
          (Ri x (g x) - WN x (Ri x (f x))) -
          (Ri x (g' x) - WN x (Ri x (f' x)))) 2 muK ≤
          eLpNorm (fun x => g x - g' x) 2 muK +
            ENNReal.ofReal L * eLpNorm (fun x => f x - f' x) 2 muK) := by
  intro B c s R Ri G M X WN muK hpos
  have hKm : MeasurableSet K := hK.measurableSet
  have hae : ∀ᵐ x ∂muK, x ∈ K := ae_restrict_mem hKm
  -- accepted 792: one coefficient bound and fibre subtraction on K
  have H792 : ∃ L : ℝ, 0 ≤ L ∧
      (∀ x ∈ K, ∀ z : CValue, ‖WN x z‖ ≤ L * ‖z‖) ∧
      (∀ x ∈ K, ∀ z w : CValue, WN x (z - w) = WN x z - WN x w) :=
    Input2OrdinaryCompactRemainderBound158.compact_remainder_bound d hs K hK hpos
  obtain ⟨L, hL0, hWb, hWs⟩ := H792
  -- accepted 772: regularity and circle law of the actual normalized phase
  have H772 : ∀ x : Fin 3 → ℝ, 0 < B x →
      ContDiffAt ℝ 2 c x ∧ ContDiffAt ℝ 2 s x ∧
      c x ^ 2 + s x ^ 2 = 1 ∧
      (∀ v : Fin 3 → ℝ,
        c x * (fderiv ℝ c x v) + s x * (fderiv ℝ s x v) = 0) ∧
      fderiv ℝ c x (Pi.single (2 : Fin 3) 1) = 0 ∧
      fderiv ℝ s x (Pi.single (2 : Fin 3) 1) = 0 :=
    (Input2OrdinaryPhaseRegularity142.ordinary_phase_regularity d).1
  -- accepted 784: joint continuity of the actual WN at positive modulus and height
  have hcont : ∀ x : Fin 3 → ℝ, 0 < B x → 0 < x 2 → ∀ z : CValue,
      ContinuousAt (fun p : (Fin 3 → ℝ) × CValue => WN p.1 p.2) (x, z) :=
    (Input2OrdinaryFullRemainder143.ordinary_full_remainder d hs).2.1
  -- the inverse gauge is a pointwise isometry on K and respects subtraction
  have hRsub : ∀ x : Fin 3 → ℝ, ∀ z w : CValue, Ri x (z - w) = Ri x z - Ri x w :=
    fun x z w => Input2OrdinaryFullRemainder143.Rc_sub _ _ z w
  have hRnorm : ∀ x ∈ K, ∀ z : CValue, ‖Ri x z‖ = ‖z‖ := fun x hx z =>
    Input2OrdinaryPhaseAlgebra139.norm_R _ _
      (by rw [neg_sq]; exact (H772 x (hpos x hx).1).2.2.1) z
  -- continuity on K ×ˢ univ of both variable-coefficient maps
  have hRc : ContinuousOn (fun p : (Fin 3 → ℝ) × CValue => Ri p.1 p.2) (K ×ˢ univ) := by
    intro p hp
    have hB := (hpos p.1 hp.1).1
    exact (Input2OrdinaryFullRemainder143.Rc_continuousAt
      ((H772 p.1 hB).1.continuousAt.comp continuousAt_fst)
      ((H772 p.1 hB).2.1.continuousAt.comp continuousAt_fst).neg
      continuousAt_snd).continuousWithinAt
  have hWc : ContinuousOn (fun p : (Fin 3 → ℝ) × CValue => WN p.1 p.2) (K ×ˢ univ) :=
    fun p hp => (hcont p.1 (hpos p.1 hp.1).1 (hpos p.1 hp.1).2 p.2).continuousWithinAt
  -- first discriminator: a.e.-strong measurability of the actual variable-gauge outputs
  have hRm : ∀ u : (Fin 3 → ℝ) → CValue, AEStronglyMeasurable u muK →
      AEStronglyMeasurable (fun x => Ri x (u x)) muK := fun u hu =>
    aesm_on (F := fun p : (Fin 3 → ℝ) × CValue => Ri p.1 p.2) hKm hRc hu
  have hWm : ∀ u : (Fin 3 → ℝ) → CValue, AEStronglyMeasurable u muK →
      AEStronglyMeasurable (fun x => WN x (u x)) muK := fun u hu =>
    aesm_on (F := fun p : (Fin 3 → ℝ) × CValue => WN p.1 p.2) hKm hWc hu
  have hWbR : ∀ x ∈ K, ∀ z : CValue, ‖WN x (Ri x z)‖ ≤ L * ‖z‖ := fun x hx z =>
    (hWb x hx (Ri x z)).trans_eq (by rw [hRnorm x hx z])
  refine ⟨L, hL0, ?_, ?_⟩
  · intro f g hf hg
    have hRf : MemLp (fun x => Ri x (f x)) 2 muK :=
      hf.of_le (hRm f hf.1) (hae.mono fun x hx => (hRnorm x hx (f x)).le)
    have hRg : MemLp (fun x => Ri x (g x)) 2 muK :=
      hg.of_le (hRm g hg.1) (hae.mono fun x hx => (hRnorm x hx (g x)).le)
    have hWf : MemLp (fun x => WN x (Ri x (f x))) 2 muK :=
      hf.of_le_mul (hWm _ (hRm f hf.1)) (hae.mono fun x hx => hWbR x hx (f x))
    exact ⟨hRf, hRg.sub hWf, eLpNorm_congr_norm_ae (hae.mono fun x hx => hRnorm x hx (f x))⟩
  · intro f g f' g' hf hg hf' hg'
    refine ⟨eLpNorm_congr_norm_ae (hae.mono fun x hx => ?_), ?_⟩
    · show ‖Ri x (f x) - Ri x (f' x)‖ = ‖f x - f' x‖
      rw [← hRsub x, hRnorm x hx]
    have hP : AEStronglyMeasurable (fun x => Ri x (g x - g' x)) muK :=
      hRm (fun x => g x - g' x) (hg.1.sub hg'.1)
    have hQ : AEStronglyMeasurable (fun x => WN x (Ri x (f x - f' x))) muK :=
      hWm (fun x => Ri x (f x - f' x)) (hRm (fun x => f x - f' x) (hf.1.sub hf'.1))
    have hD : (fun x => (Ri x (g x) - WN x (Ri x (f x))) - (Ri x (g' x) - WN x (Ri x (f' x))))
        =ᵐ[muK] (fun x => Ri x (g x - g' x)) - (fun x => WN x (Ri x (f x - f' x))) :=
      hae.mono fun x hx => by
        show (Ri x (g x) - WN x (Ri x (f x))) - (Ri x (g' x) - WN x (Ri x (f' x))) =
          Ri x (g x - g' x) - WN x (Ri x (f x - f' x))
        rw [hRsub x, hRsub x, hWs x hx, sub_sub_sub_comm]
    calc eLpNorm (fun x => (Ri x (g x) - WN x (Ri x (f x))) -
            (Ri x (g' x) - WN x (Ri x (f' x)))) 2 muK
        = eLpNorm ((fun x => Ri x (g x - g' x)) - (fun x => WN x (Ri x (f x - f' x)))) 2 muK :=
          eLpNorm_congr_ae hD
      _ ≤ eLpNorm (fun x => Ri x (g x - g' x)) 2 muK +
            eLpNorm (fun x => WN x (Ri x (f x - f' x))) 2 muK :=
          eLpNorm_sub_le hP hQ one_le_two
      _ ≤ eLpNorm (fun x => g x - g' x) 2 muK +
            ENNReal.ofReal L * eLpNorm (fun x => f x - f' x) 2 muK :=
          add_le_add
            (eLpNorm_congr_norm_ae (hae.mono fun x hx => hRnorm x hx (g x - g' x))).le
            (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
              (hae.mono fun x hx => hWbR x hx (f x - f' x)) 2)

end Input2OrdinaryCompactGaugeLp158
