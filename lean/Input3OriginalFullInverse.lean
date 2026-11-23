import Input3OriginalFiniteForcing

open Set Filter KWTargetPerturbation KWXprimeU1
open Input3OriginalProjectors (Q)
open Input3ModeCommutation (Fchart)
open KWFprime255 (Fprime)
open MWLitLprimeCLM775 (Lprime)
open MWLitL8CshellLeanTwin1192 (L8PropShell1192)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3FiniteForcing

def BoundedFiniteApproximation : Prop := ∀ f : Fprime, ∃ a : ℕ → Fprime,
  (∀ n, IsFinF (a n) ∧ ‖a n‖ ≤ 16*‖f‖) ∧
  ∀ p∈Q, Tendsto (fun n => Fchart (a n) p) atTop (𝓝 (Fchart f p))

def BoundedLimitClosure : Prop := ∀ (u : ℕ → Xprime) (f : Fprime) (M : ℝ),
  (∀ n, ‖u n‖ ≤ M) →
  (∀ p∈Q, Tendsto (fun n => Fchart (Lprime (u n)) p) atTop (𝓝 (Fchart f p))) →
  ∃ v : Xprime, Lprime v = f ∧ ‖v‖ ≤ M

theorem exists_full (hA : BoundedFiniteApproximation) (hB : BoundedLimitClosure)
    (C : ℝ) (hL8 : L8PropShell1192 C) (f : Fprime) :
    ∃ u : Xprime, Lprime u = f ∧ ‖u‖ ≤ 16*C*‖f‖ := by
  obtain ⟨a,ha,ht⟩ := hA f
  choose u hu using fun n => (finite_solve_bound C hL8 (a n) (ha n).1).exists
  apply hB u f
  · intro n
    exact (hu n).2.2.trans ((mul_le_mul_of_nonneg_left (ha n).2 hL8.1).trans_eq (by ring))
  · intro p hp
    simpa only [fun n => (hu n).1] using ht p hp

theorem inverse_of_exists (C : ℝ)
    (h : ∀ f : Fprime, ∃ u : Xprime, Lprime u = f ∧ ‖u‖ ≤ C*‖f‖) :
    ∃ R : Fprime →L[ℝ] Xprime, (∀ f, ‖R f‖ ≤ C*‖f‖) ∧
      R.comp Lprime = ContinuousLinearMap.id ℝ Xprime ∧
      Lprime.comp R = ContinuousLinearMap.id ℝ Fprime := by
  have hs : Function.Surjective Lprime := fun f => (h f).imp (fun _ hv => hv.1)
  let e := LinearEquiv.ofBijective Lprime.toLinearMap ⟨Input3PhysicalInjective.injective,hs⟩
  have hright (f : Fprime) : Lprime (e.symm f) = f := e.apply_symm_apply f
  have hleft (u : Xprime) : e.symm (Lprime u) = u := e.symm_apply_apply u
  have hb (f : Fprime) : ‖e.symm f‖ ≤ C*‖f‖ := by
    obtain ⟨u,hu,hn⟩ := h f
    rw [Input3PhysicalInjective.injective ((hright f).trans hu.symm)]
    exact hn
  let R := e.symm.toLinearMap.mkContinuous C hb
  exact ⟨R,hb,ContinuousLinearMap.ext hleft,ContinuousLinearMap.ext hright⟩

theorem full_inverse (hA : BoundedFiniteApproximation) (hB : BoundedLimitClosure)
    (C : ℝ) (hL8 : L8PropShell1192 C) :
    ∃ R : Fprime →L[ℝ] Xprime, (∀ f, ‖R f‖ ≤ 16*C*‖f‖) ∧
      R.comp Lprime = ContinuousLinearMap.id ℝ Xprime ∧
      Lprime.comp R = ContinuousLinearMap.id ℝ Fprime :=
  inverse_of_exists (16*C) (exists_full hA hB C hL8)

end Input3FiniteForcing
