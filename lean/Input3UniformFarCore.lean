import Input3UniformCollarMoment
open scoped BigOperators
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3SourceBand Input3UniformCollarSlice
set_option autoImplicit false
noncomputable section
namespace Input3UniformFarCore

theorem far_eq (ζ : ℝ → ℝ) (hζ : ∀ t : ℝ, 1/32≤t → ζ t=0)
    (p q : Point) (hy : 0<p 3) (hor : 2*q 3≤p 3 ∨ 2*p 3≤q 3) (i : Fin 5) :
    (1-ζ (rT p q/p 3)) • physical i p q = physical i p q := by
  have h : |p 3 - q 3| ≤ rT p q := Real.abs_le_sqrt (le_add_of_nonneg_left
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hh : p 3/2 ≤ |p 3-q 3| := by
    rcases hor with h|h
    · rw [abs_of_nonneg (by linarith : 0≤p 3-q 3)]; linarith
    · rw [abs_of_nonpos (by linarith : p 3-q 3≤0)]; linarith
  rw [hζ _ ((le_div_iff₀ hy).2 (by linarith)),sub_zero,one_smul]

noncomputable def farSlice (ζ : ℝ → ℝ) (i : Fin 5) (p : Point) (s : ℝ) :=
  ∫ r in CubeOrthogonality1160.Q (width (p 3) s),
    ‖(1-ζ (rT p (centered p s r)/p 3)) • physical i p (centered p s r)‖

theorem slice_eq (ζ : ℝ → ℝ) (hζ : ∀ t : ℝ, 1/32≤t → ζ t=0) (i : Fin 5) (p : Point) (s : ℝ)
    (hy : 0<p 3) (hor : 2*s≤p 3 ∨ 2*p 3≤s) : farSlice ζ i p s = slice i p s := by
  unfold farSlice slice
  apply integral_congr_ae
  filter_upwards with r
  exact congrArg norm (far_eq _ hζ _ _ hy (by simpa only [centered,pt_height] using hor) i)

/-- The ordinary 920 far cutoff gives this uniform absolute bound on the central portion of each noncomparable collar. -/
theorem far_moment :
    ∃ B : ℝ, 0<B ∧ ∀ (ζ : ℝ → ℝ), (∀ t : ℝ, 1/32≤t → ζ t=0) →
      ∀ (i : Fin 5) (p : Point), p ∈ KWMW272.Slab →
      let f := fun s : ℝ => farSlice ζ i p s / s
      IntegrableOn f (Ioo 0 (p 3/2)) ∧ IntegrableOn f (Ioo (2*p 3) 4) ∧
        (∫ s in Ioo 0 (p 3/2), f s) + (∫ s in Ioo (2*p 3) 4, f s) ≤ B := by
  obtain ⟨B,hB,H⟩ := Input3UniformCollarMoment.integral_bound
  refine ⟨B,hB,?_⟩
  intro ζ hζ i p hp f
  obtain ⟨hl,hu,hval⟩ := H i p hp
  have he (s : ℝ) (h : 2*s≤p 3 ∨ 2*p 3≤s) : f s = slice i p s/s := by
    dsimp only [f]; rw [slice_eq ζ hζ i p s hp.1 h]
  have heL : f =ᵐ[volume.restrict (Ioo 0 (p 3/2))] (fun s => slice i p s/s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact he s (Or.inl (by linarith [hs.2]))
  have heH : f =ᵐ[volume.restrict (Ioo (2*p 3) 4)] (fun s => slice i p s/s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact he s (Or.inr hs.1.le)
  exact ⟨hl.congr heL.symm,hu.congr heH.symm,by rw [integral_congr_ae heL,integral_congr_ae heH]; exact hval⟩

end Input3UniformFarCore
