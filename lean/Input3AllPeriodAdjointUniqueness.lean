import Input3AllPeriodModalBoundary
import Input3SourceProduct

open Set Filter GmOffDiagSym159
open Input3OriginalProjectors (band)
open scoped Matrix Topology
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodSeparation

private theorem product_bounded {L : Filter ℝ} (f g : ℝ → ℂ)
    (hf : Tendsto f L (𝓝 0)) {C : ℝ} (hb : ∀ᶠ t in L, ‖g t‖ ≤ C) :
    Tendsto (fun s => f s*g s) L (𝓝 0) :=
  hf.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le hb)

private theorem vanishes_from_end {L : Filter ℝ} [L.NeBot] (w : ℝ → ℂ)
    (hb : ∀ᶠ s in L, s ∈ band) (hd : ∀ s ∈ band, HasDerivAt w 0 s)
    (hz : Tendsto w L (𝓝 0)) {y : ℝ} (hy : y ∈ band) : w y=0 := by
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hd s hs).deriv)
  have eq : w =ᶠ[L] fun _ => c := hb.mono fun s hs => hc s hs
  have hz' : Tendsto (fun _ : ℝ => c) L (𝓝 (0:ℂ)) := hz.congr' eq
  exact (hc y hy).trans (tendsto_nhds_unique tendsto_const_nhds hz')

/-- Exact Green-identity uniqueness. Each smooth branch is paired with the same
solution over the whole open interval. Only the projected upper trace has a limit. -/
theorem adjoint_uniqueness (K H G : ℝ → M24) (P : M24) (w : ℝ → Fin 24 → ℂ)
    (hw : ∀ s ∈ band, HasDerivAt w ((G s).mulVec (w s)) s)
    (hb : ∀ l, ∃ C : ℝ, ∀ s ∈ band, ‖w s l‖ ≤ C)
    (h4 : Tendsto (fun s => P.mulVec (w s)) (𝓝[<] 4) (𝓝 0))
    (dK : ∀ s ∈ band, ∀ i j, HasDerivAt (fun t => K t i j) (-((K s*G s) i j)) s)
    (dH : ∀ s ∈ band, ∀ i j, HasDerivAt (fun t => H t i j) (-((H s*G s) i j)) s)
    (low : ∀ i j, Tendsto (fun t => K t i j) (𝓝[>] 0) (𝓝 0))
    (top : H 4*P=H 4) (c4 : ∀ i j, ContinuousAt (fun s => H s i j) 4)
    {y : ℝ} (hy : y ∈ band) (jump : K y - H y = 1) : w y=0 := by
  have h0band : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ band := Ioo_mem_nhdsGT (by norm_num)
  have h4band : ∀ᶠ s : ℝ in 𝓝[<] 4, s ∈ band := Ioo_mem_nhdsLT (by norm_num)
  have deriv_zero (J : ℝ → M24)
      (dJ : ∀ s ∈ band, ∀ i j, HasDerivAt (fun t => J t i j) (-((J s*G s) i j)) s)
      (i : Fin 24) (s : ℝ) (hs : s ∈ band) : HasDerivAt (fun t => (J t).mulVec (w t) i) 0 s := by
    have h := Input3SourceHeight.mulVec_product J (G s) (dJ s hs) w _ (hasDerivAt_pi.mp (hw s hs)) i
    simpa only [sub_self,Matrix.mulVec_zero,Pi.zero_apply] using h
  have lo (i : Fin 24) : (K y).mulVec (w y) i=0 := by
    apply vanishes_from_end _ h0band (deriv_zero K dK i) _ hy
    have h (j : Fin 24) : Tendsto (fun s => K s i j*w s j) (𝓝[>] 0) (𝓝 0) := by
      obtain ⟨C,hC⟩ := hb j
      exact product_bounded _ _ (low i j) (h0band.mono hC)
    simpa [Matrix.mulVec,dotProduct] using tendsto_finset_sum Finset.univ (fun j _ => h j)
  have up (i : Fin 24) : (H y).mulVec (w y) i=0 := by
    apply vanishes_from_end _ h4band (deriv_zero H dH i) _ hy
    have h (j : Fin 24) : Tendsto (fun s => (H s i j-H 4 i j)*w s j) (𝓝[<] 4) (𝓝 0) := by
      obtain ⟨C,hC⟩ := hb j
      apply product_bounded _ _ _ (h4band.mono hC)
      simpa only [sub_self] using ((c4 i j).continuousWithinAt (s := Iio 4)).sub_const (H 4 i j)
    have A := tendsto_finset_sum Finset.univ (fun j _ => h j)
    have B := tendsto_finset_sum Finset.univ (fun j _ => (tendsto_pi_nhds.mp h4 j).const_mul (H 4 i j))
    have HH : Tendsto (fun s => ((H s-H 4).mulVec (w s)) i+((H 4).mulVec (P.mulVec (w s))) i)
        (𝓝[<] 4) (𝓝 0) := by simpa [Matrix.mulVec,dotProduct] using A.add B
    apply HH.congr' (Eventually.of_forall fun s => ?_)
    rw [Matrix.mulVec_mulVec,top,Matrix.sub_mulVec,Pi.sub_apply,sub_add_cancel]
  funext i
  have h := congrArg (fun B : M24 => B.mulVec (w y) i) jump
  simp only [Matrix.sub_mulVec,Pi.sub_apply,Matrix.one_mulVec] at h
  rw [lo i,up i,sub_self] at h
  exact h.symm

end Input3AllPeriodSeparation
