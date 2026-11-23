import Continuity637R277
import Consumer330
set_option autoImplicit false
namespace Input2ZeroJetPotentialContinuity070
open KWSzaHtail258 KWStaticKWAlgebra KWPrincipalSymbol
open KWA3StaticTimeSplit KWPairPrincipal314

theorem continuous_reSlots : Continuous reSlots := by
  apply continuous_pi
  intro r
  apply continuous_pi
  intro k
  exact Complex.reCLM.continuous.comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) (r, k)).continuous)

theorem continuous_valA : Continuous KWPairConsumer330.valA := by
  apply continuous_pi
  intro i
  exact continuous_apply (Fin.castAdd 4 i)

theorem continuous_valB : Continuous KWPairConsumer330.valB := by
  apply continuous_pi
  intro i
  exact continuous_apply (Fin.natAdd 4 i)

-- This helper is one real-output branch, not a premise equivalent to the target.
-- The only reduction at the supplier seam is of the named tuple map.
theorem continuous_real_zero_jet_rows :
    Continuous (fun p : (Fields × Fields) × CValue =>
      orderedRows p.1.1 p.1.2
        (KWPairConsumer330.valA (reSlots p.2))
        (KWPairConsumer330.valB (reSlots p.2)) (0 : Jets) (0 : Jets)) := by
  let tuple : (Fields × Fields) × CValue →
      Fields × Fields × Fields × Fields × Jets × Jets := fun p =>
    (p.1.1, p.1.2, KWPairConsumer330.valA (reSlots p.2),
      KWPairConsumer330.valB (reSlots p.2), (0 : Jets), (0 : Jets))
  have hA : Continuous (fun p : (Fields × Fields) × CValue => p.1.1) :=
    continuous_fst.fst
  have hP : Continuous (fun p : (Fields × Fields) × CValue => p.1.2) :=
    continuous_fst.snd
  have ha : Continuous (fun p : (Fields × Fields) × CValue =>
      KWPairConsumer330.valA (reSlots p.2)) :=
    continuous_valA.comp (continuous_reSlots.comp continuous_snd)
  have hb : Continuous (fun p : (Fields × Fields) × CValue =>
      KWPairConsumer330.valB (reSlots p.2)) :=
    continuous_valB.comp (continuous_reSlots.comp continuous_snd)
  have ht : Continuous tuple :=
    hA.prodMk (hP.prodMk (ha.prodMk (hb.prodMk
      ((continuous_const : Continuous (fun _ : (Fields × Fields) × CValue =>
        (0 : Jets))).prodMk continuous_const))))
  have hr := KWHx637.rows_continuous.comp ht
  dsimp only [tuple] at hr
  exact hr

theorem continuous_imSlots : Continuous imSlots := by
  apply continuous_pi
  intro r
  apply continuous_pi
  intro k
  exact Complex.imCLM.continuous.comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) (r, k)).continuous)

theorem continuous_imag_zero_jet_rows :
    Continuous (fun p : (Fields × Fields) × CValue =>
      orderedRows p.1.1 p.1.2
        (KWPairConsumer330.valA (imSlots p.2))
        (KWPairConsumer330.valB (imSlots p.2)) (0 : Jets) (0 : Jets)) := by
  let tuple : (Fields × Fields) × CValue →
      Fields × Fields × Fields × Fields × Jets × Jets := fun p =>
    (p.1.1, p.1.2, KWPairConsumer330.valA (imSlots p.2),
      KWPairConsumer330.valB (imSlots p.2), (0 : Jets), (0 : Jets))
  have hA : Continuous (fun p : (Fields × Fields) × CValue => p.1.1) :=
    continuous_fst.fst
  have hP : Continuous (fun p : (Fields × Fields) × CValue => p.1.2) :=
    continuous_fst.snd
  have ha : Continuous (fun p : (Fields × Fields) × CValue =>
      KWPairConsumer330.valA (imSlots p.2)) :=
    continuous_valA.comp (continuous_imSlots.comp continuous_snd)
  have hb : Continuous (fun p : (Fields × Fields) × CValue =>
      KWPairConsumer330.valB (imSlots p.2)) :=
    continuous_valB.comp (continuous_imSlots.comp continuous_snd)
  have ht : Continuous tuple :=
    hA.prodMk (hP.prodMk (ha.prodMk (hb.prodMk
      ((continuous_const : Continuous (fun _ : (Fields × Fields) × CValue =>
        (0 : Jets))).prodMk continuous_const))))
  have hr := KWHx637.rows_continuous.comp ht
  dsimp only [tuple] at hr
  exact hr

theorem continuous_complexify :
    Continuous (fun p : (Fin 8 → Vec) × (Fin 8 → Vec) => complexify p.1 p.2) := by
  apply (PiLp.continuousLinearEquiv (𝕜 := ℝ) (p := 2)
    (β := fun _ : Fin 8 × Fin 3 => ℂ)).symm.continuous.comp
  apply continuous_pi
  intro rk
  have ha : Continuous (fun p : (Fin 8 → Vec) × (Fin 8 → Vec) => p.1 rk.1 rk.2) :=
    (continuous_apply rk.2).comp ((continuous_apply rk.1).comp continuous_fst)
  have hb : Continuous (fun p : (Fin 8 → Vec) × (Fin 8 → Vec) => p.2 rk.1 rk.2) :=
    (continuous_apply rk.2).comp ((continuous_apply rk.1).comp continuous_snd)
  exact (Complex.continuous_ofReal.comp ha).add
    (continuous_const.mul (Complex.continuous_ofReal.comp hb))

theorem continuous_zero_jet_formula :
    Continuous (fun p : (Fields × Fields) × CValue =>
      complexify
        (normalize (orderedRows p.1.1 p.1.2
          (KWPairConsumer330.valA (reSlots p.2))
          (KWPairConsumer330.valB (reSlots p.2)) (0 : Jets) (0 : Jets)))
        (normalize (orderedRows p.1.1 p.1.2
          (KWPairConsumer330.valA (imSlots p.2))
          (KWPairConsumer330.valB (imSlots p.2)) (0 : Jets) (0 : Jets)))) := by
  have hr := KWHx637.normalize_continuous.comp continuous_real_zero_jet_rows
  have hi := KWHx637.normalize_continuous.comp continuous_imag_zero_jet_rows
  exact continuous_complexify.comp (hr.prodMk hi)

end Input2ZeroJetPotentialContinuity070
