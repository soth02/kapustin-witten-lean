import Cut443
noncomputable section
set_option autoImplicit false
open Set
namespace KWCut443
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWOneSided419
noncomputable def BPropCut (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k)
    (lam : ℝ) (Om : ℕ → Set Point) (N : ℕ) : Prop :=
  KWMW248.BProp (D268 k Lm Gm) lam Om N (XlamS1 k lam) (HmuS1cut k)
theorem hmuCut_weightedHolder (r : ℝ → ℝ) (hr : ∀ y : ℝ, 0 < y → y ≤ 1 → r y = y) {k : ℕ} {mu : ℝ}
    {Om : Set Point} (hOm : KWA3HolderSpace.HeightPatch Om) (hbox : Om ⊆ Q0box k) {v : MState k}
    (hv : v ∈ HmuGCut r k (1/3) mu) : KWA3HolderSpace.WeightedHolderOn Om mu (1/3) (T268 k v) := by
  simp only [HmuGCut, Set.mem_setOf_eq] at hv
  obtain ⟨_, C, hC, ⟨h1, h2⟩, _⟩ := hv
  refine ⟨C, hC, fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · have e := hr _ (hOm p hp).1 (hOm p hp).2
    have := h1 p ⟨hbox hp, le_trans (hOm p hp).2 (by norm_num)⟩
    dsimp only at this
    rw [e] at this
    exact this
  · have e := hr _ (hOm p hp).1 (hOm p hp).2
    have e' := hr _ (hOm q hq).1 (hOm q hq).2
    have := h2 p ⟨hbox hp, le_trans (hOm p hp).2 (by norm_num)⟩ q ⟨hbox hq, le_trans (hOm q hq).2 (by norm_num)⟩ (by rw [e]; exact hpq)
    dsimp only at this
    rw [e, e'] at this
    exact this

theorem hmuS1cut_weightedHolder {k : ℕ} {mu : ℝ} {Om : Set Point} (hOm : KWA3HolderSpace.HeightPatch Om)
    (hbox : Om ⊆ Q0box k) {v : MState k} (hv : v ∈ HmuS1cut k mu) :
    KWA3HolderSpace.WeightedHolderOn Om mu (1/3) (T268 k v) :=
  hmuCut_weightedHolder rS1 (fun _ _ h => rS1_lo h) hOm hbox hv.2

theorem bpropCut_of_clause1 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Om : ℕ → Set Point) (N : ℕ)
    (hb1 : ∀ n < N, ∀ w : Correction, OrdinaryDomainData (Om n) lam w →
      (D268 k Lm Gm).ext (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) ∈ Xlam k lam)
    (hbox : ∀ n < N, Om n ⊆ Q0box k) (hP2 : ∀ n, Om (n + 1) ⊆ Om n) (hH : ∀ n, KWA3HolderSpace.HeightPatch (Om n)) :
    BPropCut k Lm Gm lam Om N :=
  ⟨fun n hn w hw => ⟨KWExtXlamS329.extSeam_of_box k Lm Gm lam Om N hbox n hn w hw,
    (ext_mem_XlamW_iff rS1 (fun _ _ h => rS1_lo h) k lam (hH n) _ hw.2.1).2 (hb1 n hn w hw)⟩,
   fun n hn _ _ _ _ hx => hmuS1cut_weightedHolder (hH (n + 1)) ((hP2 n).trans (hbox n hn)) hx⟩


end KWCut443
