import FiniteHolderJetsClosure

noncomputable section
set_option autoImplicit false
namespace KWFiniteHolderJets
open KWTargetPerturbation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem jets_prod {alpha : ℝ} (n : ℕ) {f : Point → E} {g : Point → F}
    (hf : FiniteHolderJets alpha n f) (hg : FiniteHolderJets alpha n g) :
    FiniteHolderJets alpha n (fun x => (f x,g x)) := by
  simpa using jets_add n (jets_clm n (ContinuousLinearMap.inl ℝ E F) hf)
    (jets_clm n (ContinuousLinearMap.inr ℝ E F) hg)

theorem jets_pi {I : Type*} [Fintype I] [DecidableEq I] {alpha : ℝ}
    (n : ℕ) (f : I → Point → E) (hf : ∀i,FiniteHolderJets alpha n (f i)) :
    FiniteHolderJets alpha n (fun x i => f i x) := by
  have h := jets_sum n Finset.univ
    (fun i x => (ContinuousLinearMap.single ℝ (fun _ : I => E) i) (f i x))
    (fun i _ => jets_clm n (ContinuousLinearMap.single ℝ (fun _ : I => E) i) (hf i))
  convert h using 1
  funext x i
  simp [ContinuousLinearMap.single_apply,Pi.single_apply]

end KWFiniteHolderJets
