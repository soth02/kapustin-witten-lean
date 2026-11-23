import FiniteHolderJetsExponent

/-! One induction in arbitrary derivative order supplies the cutoff and
bilinear closure needed by the actual KW source. -/
set_option autoImplicit false
noncomputable section
namespace KWFiniteHolderJets
open KWTargetPerturbation KWTargetEnergy
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem jet_derivative_add {f g : Point → E} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (i : Fin 4) :
    jetDerivative (fun p => f p+g p) i = fun p => jetDerivative f i p+jetDerivative g i p := by
  funext p
  simp [jetDerivative,fderiv_add (hf p) (hg p)]

theorem jet_derivative_clm (L : E →L[ℝ] F) {f : Point → E}
    (hf : Differentiable ℝ f) (i : Fin 4) :
    jetDerivative (fun p => L (f p)) i = fun p => L (jetDerivative f i p) := by
  funext p
  have he := (L.hasFDerivAt.comp p (hf p).hasFDerivAt).fderiv
  change fderiv ℝ (fun p => L (f p)) p = _ at he
  change fderiv ℝ (fun p => L (f p)) p (coordinateVector i) = _
  rw [he]
  rfl

theorem jet_derivative_apply {f : Point → E →L[ℝ] F} {g : Point → E}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin 4) :
    jetDerivative (fun p => f p (g p)) i =
      fun p => f p (jetDerivative g i p)+jetDerivative f i p (g p) := by
  funext p
  change fderiv ℝ (fun p => f p (g p)) p (coordinateVector i) = _
  rw [fderiv_clm_apply (hf p) (hg p)]
  rfl

theorem jets_const (alpha : ℝ) (n : ℕ) (e : E) :
    FiniteHolderJets alpha n (fun _ : Point => e) := by
  induction n generalizing e with
  | zero => exact ⟨contDiff_const,bounded_holder_const e⟩
  | succ n ih =>
    refine ⟨contDiff_const,bounded_holder_const e,?_⟩
    intro i
    have he : jetDerivative (fun _ : Point => e) i = fun _ => (0:E) := by
      funext p
      simp [jetDerivative]
    rw [he]
    exact ih (0:E)

theorem jets_add {alpha : ℝ} (n : ℕ) {f g : Point → E}
    (hf : FiniteHolderJets alpha n f) (hg : FiniteHolderJets alpha n g) :
    FiniteHolderJets alpha n (fun p => f p+g p) := by
  induction n generalizing f g with
  | zero => exact ⟨hf.1.add hg.1,bounded_holder_add f g hf.2 hg.2⟩
  | succ n ih =>
    refine ⟨hf.1.add hg.1,bounded_holder_add f g hf.2.1 hg.2.1,?_⟩
    intro i
    rw [jet_derivative_add (hf.1.differentiable (by simp)) (hg.1.differentiable (by simp))]
    exact ih (hf.2.2 i) (hg.2.2 i)

theorem jets_clm {alpha : ℝ} (n : ℕ) (L : E →L[ℝ] F) {f : Point → E}
    (hf : FiniteHolderJets alpha n f) : FiniteHolderJets alpha n (fun p => L (f p)) := by
  induction n generalizing f with
  | zero => exact ⟨L.contDiff.comp hf.1,bounded_holder_clm L f hf.2⟩
  | succ n ih =>
    refine ⟨L.contDiff.comp hf.1,bounded_holder_clm L f hf.2.1,?_⟩
    intro i
    rw [jet_derivative_clm L (hf.1.differentiable (by simp))]
    exact ih (hf.2.2 i)

theorem jets_neg {alpha : ℝ} (n : ℕ) {f : Point → E} (hf : FiniteHolderJets alpha n f) :
    FiniteHolderJets alpha n (fun p => -f p) := by
  simpa using jets_clm n (-ContinuousLinearMap.id ℝ E) hf

theorem jets_apply {alpha : ℝ} (n : ℕ) {f : Point → E →L[ℝ] F} {g : Point → E}
    (hf : FiniteHolderJets alpha n f) (hg : FiniteHolderJets alpha n g) :
    FiniteHolderJets alpha n (fun p => f p (g p)) := by
  induction n generalizing f g with
  | zero => exact ⟨hf.1.clm_apply hg.1,bounded_holder_apply f g hf.2 hg.2⟩
  | succ n ih =>
    refine ⟨hf.1.clm_apply hg.1,bounded_holder_apply f g hf.2.1 hg.2.1,?_⟩
    intro i
    rw [jet_derivative_apply (hf.1.differentiable (by simp)) (hg.1.differentiable (by simp))]
    exact jets_add n (ih (jets_order_succ n hf) (hg.2.2 i))
      (ih (hf.2.2 i) (jets_order_succ n hg))

theorem jets_smul {alpha : ℝ} (n : ℕ) {f : Point → ℝ} {g : Point → E}
    (hf : FiniteHolderJets alpha n f) (hg : FiniteHolderJets alpha n g) :
    FiniteHolderJets alpha n (fun p => f p • g p) := by
  exact jets_apply n (jets_clm n (ContinuousLinearMap.lsmul ℝ ℝ) hf) hg

theorem jets_sum {alpha : ℝ} (n : ℕ) {I : Type*} (s : Finset I) (f : I → Point → E)
    (hf : ∀i∈s,FiniteHolderJets alpha n (f i)) :
    FiniteHolderJets alpha n (fun p => ∑i∈s,f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using jets_const alpha n (0:E)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using jets_add n (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem jets_smooth_compact {alpha : ℝ} (ha : 0≤alpha) (ha1 : alpha≤1) (n : ℕ)
    {f : Point → E} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    FiniteHolderJets alpha n f := by
  induction n generalizing f with
  | zero => exact ⟨hf.of_le (by simp),bounded_holder_smooth ha ha1 f hf hc⟩
  | succ n ih =>
    refine ⟨hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (n+1)),
      bounded_holder_smooth ha ha1 f hf hc,?_⟩
    intro i
    exact ih ((contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const)
      (jet_derivative_compact hc i)

end KWFiniteHolderJets
