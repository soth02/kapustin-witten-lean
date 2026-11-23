import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2
import PrimitiveIBP402

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

namespace Input2WeakODE402

/-- A function vanishing off `Icc p q` has whole-line integral equal to its interval integral. -/
theorem integral_eq_intervalIntegral_of_vanish_1430 {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p q : ℝ} (hpq : p ≤ q) (f : ℝ → E)
    (hf : ∀ x, x ∉ Set.Icc p q → f x = 0) :
    ∫ x, f x = ∫ x in p..q, f x := by
  rw [intervalIntegral.integral_of_le hpq, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero hf]

/-- Local integrability on `Ioo a c` gives interval integrability between two points of it. -/
theorem intervalIntegrable_of_locallyIntegrableOn_1430 {F : Type} [NormedAddCommGroup F]
    {a c p q : ℝ} (g : ℝ → F) (hg : LocallyIntegrableOn g (Set.Ioo a c))
    (hp : p ∈ Set.Ioo a c) (hq : q ∈ Set.Ioo a c) : IntervalIntegrable g volume p q :=
  (hg.integrableOn_compact_subset (Set.ordConnected_Ioo.uIcc_subset hp hq)
    isCompact_uIcc).intervalIntegrable

/-- Part (i): the primitive based at `b0` is continuous on the open interval. -/
theorem primitive_continuousOn_1430 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a c b0 : ℝ} (hb0 : b0 ∈ Set.Ioo a c) (g : ℝ → F)
    (hg : LocallyIntegrableOn g (Set.Ioo a c)) :
    ContinuousOn (fun b => ∫ s in b0..b, g s) (Set.Ioo a c) := by
  intro x hx
  obtain ⟨p, hap, hp⟩ := exists_between (lt_min hx.1 hb0.1)
  obtain ⟨q, hq, hqc⟩ := exists_between (max_lt hx.2 hb0.2)
  have hp' := lt_min_iff.mp hp
  have hq' := max_lt_iff.mp hq
  have hpq : p ≤ q := by linarith [hp'.1, hq'.1]
  have hI := intervalIntegrable_of_locallyIntegrableOn_1430 g hg
    ⟨hap, by linarith [hp'.1, hx.2]⟩ ⟨by linarith [hq'.1, hx.1], hqc⟩
  have hb0' : b0 ∈ Set.uIcc p q := by
    rw [Set.uIcc_of_le hpq]; exact ⟨hp'.2.le, hq'.2.le⟩
  have hcont := intervalIntegral.continuousOn_primitive_interval' hI hb0'
  have hnhds : Set.uIcc p q ∈ nhds x := by
    rw [Set.uIcc_of_le hpq]; exact Icc_mem_nhds hp'.1 hq'.1
  exact (hcont.continuousAt hnhds).continuousWithinAt

theorem primitive_weak_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a c b0 : ℝ} (hb0 : b0 ∈ Set.Ioo a c) (g : ℝ → F)
    (hg : LocallyIntegrableOn g (Set.Ioo a c)) :
    ContinuousOn (fun b => ∫ s in b0..b, g s) (Set.Ioo a c) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a c →
      ∫ b, deriv φ b • (∫ s in b0..b, g s) = -∫ b, φ b • g b := by
  refine ⟨primitive_continuousOn_1430 hb0 g hg, ?_⟩
  intro φ hφ hcs hsupp
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hd : Continuous (deriv φ) := hφ1.continuous_deriv le_rfl
  -- localize: K = {b0} ∪ tsupport φ is a nonempty compact subset of Ioo a c
  set K : Set ℝ := insert b0 (tsupport φ) with hK
  have hKc : IsCompact K := hcs.isCompact.insert b0
  have hKne : K.Nonempty := ⟨b0, Set.mem_insert _ _⟩
  have hKsub : K ⊆ Set.Ioo a c := Set.insert_subset hb0 hsupp
  have hm := hKsub (hKc.sInf_mem hKne)
  have hM := hKsub (hKc.sSup_mem hKne)
  have hlo : ∀ x ∈ K, sInf K ≤ x := fun x hx => csInf_le hKc.bddBelow hx
  have hhi : ∀ x ∈ K, x ≤ sSup K := fun x hx => le_csSup hKc.bddAbove hx
  have hmM : sInf K ≤ sSup K := hlo _ (hKc.sSup_mem hKne)
  set p : ℝ := (a + sInf K) / 2 with hpdef
  set q : ℝ := (sSup K + c) / 2 with hqdef
  have hpm : p < sInf K := by rw [hpdef]; linarith [hm.1]
  have hMq : sSup K < q := by rw [hqdef]; linarith [hM.2]
  have hpq : p ≤ q := by linarith
  have hpI : p ∈ Set.Ioo a c := ⟨by rw [hpdef]; linarith [hm.1], by linarith [hM.2]⟩
  have hqI : q ∈ Set.Ioo a c := ⟨by linarith [hm.1], by rw [hqdef]; linarith [hM.2]⟩
  have hKpq : ∀ x ∈ K, x ∈ Set.Ioo p q := fun x hx =>
    ⟨lt_of_lt_of_le hpm (hlo x hx), lt_of_le_of_lt (hhi x hx) hMq⟩
  have hb0pq : b0 ∈ Set.Ioo p q := hKpq b0 (Set.mem_insert _ _)
  have hnot : ∀ x, x ∉ Set.Ioo p q → φ x = 0 := by
    intro x hx
    apply image_eq_zero_of_nmem_tsupport
    intro hxs
    exact hx (hKpq x (Set.mem_insert_of_mem _ hxs))
  have hφ0 : ∀ x, x ∉ Set.Icc p q → φ x = 0 := fun x hx =>
    hnot x (fun h => hx (Set.Ioo_subset_Icc_self h))
  have hdφ0 : ∀ x, x ∉ Set.Icc p q → deriv φ x = 0 := by
    intro x hx
    have hxs : x ∉ tsupport φ := fun hxs =>
      hx (Set.Ioo_subset_Icc_self (hKpq x (Set.mem_insert_of_mem _ hxs)))
    rw [(not_mem_tsupport_iff_eventuallyEq.mp hxs).deriv_eq]
    simp
  have hp0 : φ p = 0 := hnot p (fun h => lt_irrefl _ h.1)
  have hq0 : φ q = 0 := hnot q (fun h => lt_irrefl _ h.2)
  have hgI : IntervalIntegrable g volume p q :=
    intervalIntegrable_of_locallyIntegrableOn_1430 g hg hpI hqI
  have hgI0 : IntervalIntegrable g volume p b0 :=
    intervalIntegrable_of_locallyIntegrableOn_1430 g hg hpI hb0
  -- both whole-line integrals are interval integrals over p..q
  have h1 : ∫ b, deriv φ b • (∫ s in b0..b, g s) =
      ∫ b in p..q, deriv φ b • (∫ s in b0..b, g s) :=
    integral_eq_intervalIntegral_of_vanish_1430 hpq _ (fun x hx => by simp [hdφ0 x hx])
  have h2 : ∫ b, φ b • g b = ∫ b in p..q, φ b • g b :=
    integral_eq_intervalIntegral_of_vanish_1430 hpq _ (fun x hx => by simp [hφ0 x hx])
  rw [h1, h2]
  -- rebase the primitive at p
  have hcongr : ∫ b in p..q, deriv φ b • (∫ s in b0..b, g s) =
      ∫ b in p..q, (deriv φ b • (∫ s in p..b, g s) - deriv φ b • (∫ s in p..b0, g s)) := by
    apply intervalIntegral.integral_congr
    intro b hb
    have hbI : b ∈ Set.Ioo a c := (Set.ordConnected_Ioo.uIcc_subset hpI hqI) hb
    change deriv φ b • (∫ s in b0..b, g s) =
      deriv φ b • (∫ s in p..b, g s) - deriv φ b • (∫ s in p..b0, g s)
    rw [← smul_sub, intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_of_locallyIntegrableOn_1430 g hg hpI hbI) hgI0]
  have hA : IntervalIntegrable (fun b => deriv φ b • (∫ s in p..b, g s)) volume p q :=
    (hd.continuousOn.smul
      (intervalIntegral.continuousOn_primitive_interval' hgI Set.left_mem_uIcc)).intervalIntegrable
  have hB : IntervalIntegrable (fun b => deriv φ b • (∫ s in p..b0, g s)) volume p q :=
    (hd.smul continuous_const).intervalIntegrable p q
  rw [hcongr, intervalIntegral.integral_sub hA hB, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hφ1.differentiable le_rfl x)
      (hd.intervalIntegrable p q)]
  simp only [hp0, hq0, sub_self, zero_smul, sub_zero]
  exact integral_deriv_smul_primitive hpq φ hφ1 hp0 hq0 g hgI

end Input2WeakODE402
