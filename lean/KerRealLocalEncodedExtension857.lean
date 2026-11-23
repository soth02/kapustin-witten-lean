import KerRealLocalForcingCutoff854
import KerRealInhomogeneousCircleCorrection851
set_option autoImplicit false
open scoped ContDiff
noncomputable section
open KWSequential713 KWA3StaticSlices KerRealRemovableCRBridge829
namespace KerRealLocalEncodedExtension857

theorem embed_contDiff (r : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun u : ℂ × ℝ => embed r u.1 u.2) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · simpa [embed] using contDiff_const.add (Complex.reCLM.contDiff.comp contDiff_fst)
  · simpa [embed] using Complex.imCLM.contDiff.comp contDiff_fst
  · simpa [embed] using (contDiff_snd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u : ℂ × ℝ => u.2))

theorem embed_off_line_iff (r : ℝ) (a : ℂ) (t : ℝ) :
    ¬ ((embed r a t) 0 = r ∧ (embed r a t) 1 = 0) ↔ a ≠ 0 := by
  constructor
  · intro h ha
    subst a
    exact h (by simp [embed])
  · intro ha h
    apply ha
    apply Complex.ext
    · have hh := h.1
      change r + a.re = r at hh
      change a.re = 0
      linarith
    · simpa [embed] using h.2

theorem encode_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (f : E → PairValue)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f S) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun x => encode (f x)) S := by
  have h0 := Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((EuclideanSpace.proj (0 : Fin 2)).contDiff.comp_contDiffOn hf)
  have h1 := Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((EuclideanSpace.proj (1 : Fin 2)).contDiff.comp_contDiffOn hf)
  exact h0.sub (contDiffOn_const.mul h1)

theorem encoded_forcing (weight : SpatialPoint → ℝ)
    (f c K : SpatialPoint → PairValue) (r t : ℝ) (a : ℂ)
    (hf : DifferentiableAt ℝ f (embed r a t))
    (hrel : MuRelations weight c K f (embed r a t)) :
    dbar (fun w => encode (f (embed r w t))) a =
      ((weight (embed r a t))⁻¹ : ℂ) *
        ((c (embed r a t) 1 : ℂ) + Complex.I * (c (embed r a t) 0 : ℂ)) / 2 := by
  rw [dbar_encode_embed f r t a hf, hrel.2.2, hrel.2.1]
  push_cast
  ring

theorem encoded_local_extension
    (U : Set SpatialPoint) (hU : IsOpen U) (r : ℝ) (p : SpatialPoint)
    (hp : p ∈ U) (hp0 : p 0 = r) (hp1 : p 1 = 0)
    (weight : SpatialPoint → ℝ) (f c K : SpatialPoint → PairValue)
    (hw : ContDiffOn ℝ (∞ : WithTop ℕ∞) weight U)
    (hpos : ∀ z ∈ U, 0 < weight z)
    (hc : ContDiffOn ℝ (∞ : WithTop ℕ∞) c U)
    (hK : ContDiffOn ℝ (∞ : WithTop ℕ∞) K U)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f
      {z | z ∈ U ∧ ¬ (z 0 = r ∧ z 1 = 0)})
    (hbound : ∃ C : ℝ, ∀ z ∈ U, ¬ (z 0 = r ∧ z 1 = 0) → ‖f z‖ ≤ C)
    (hrel : ∀ z ∈ U, ¬ (z 0 = r ∧ z 1 = 0) → MuRelations weight c K f z) :
    ∃ R : ℝ, 0 < R ∧ ∃ J : Set ℝ, IsOpen J ∧ p 2 ∈ J ∧
      (∀ a : ℂ, ∀ t : ℝ, ‖a‖ ≤ 4*R → t ∈ J → embed r a t ∈ U) ∧
      ∃ G : ℂ × ℝ → ℂ,
        ContDiffOn ℝ (∞ : WithTop ℕ∞) G {u | ‖u.1‖ < R ∧ u.2 ∈ J} ∧
        (∀ a : ℂ, ∀ t : ℝ, ‖a‖ < R → a ≠ 0 → t ∈ J →
          G (a,t) = encode (f (embed r a t))) ∧
        (∀ a : ℂ, ∀ t : ℝ, ‖a‖ < R → t ∈ J →
          dbar (fun w : ℂ => G (w,t)) a =
            ((weight (embed r a t))⁻¹ : ℂ) *
              ((c (embed r a t) 1 : ℂ) + Complex.I * (c (embed r a t) 0 : ℂ)) / 2) := by
  let g : ℂ × ℝ → ℂ := fun u =>
    ((weight (embed r u.1 u.2))⁻¹ : ℂ) *
      ((c (embed r u.1 u.2) 1 : ℂ) + Complex.I * (c (embed r u.1 u.2) 0 : ℂ)) / 2
  have he := embed_contDiff r
  have hw' := hw.comp he.contDiffOn (fun _ h => h)
  have hc' := hc.comp he.contDiffOn (fun _ h => h)
  have hwInv := hw'.inv (fun u hu => ne_of_gt (hpos _ hu))
  have hcw := Complex.ofRealCLM.contDiff.comp_contDiffOn hwInv
  have hc0 := Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((EuclideanSpace.proj (0 : Fin 2)).contDiff.comp_contDiffOn hc')
  have hc1 := Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((EuclideanSpace.proj (1 : Fin 2)).contDiff.comp_contDiffOn hc')
  have hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g {u | embed r u.1 u.2 ∈ U} := by
    simpa only [g, Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_inv] using
      (hcw.mul (hc1.add ((contDiffOn_const (c := Complex.I)).mul hc0))).div_const 2
  obtain ⟨R, hR, J, hJ, hpJ, hcyl, q, hq, hqg, hsupp⟩ :=
    KerRealLocalForcingCutoff854.supported_forcing_on_cylinder U hU r p hp hp0 hp1 g hg
  let F : ℂ × ℝ → ℂ := fun u => encode (f (embed r u.1 u.2))
  have hF : ContDiffOn ℝ (∞ : WithTop ℕ∞) F
      {u : ℂ × ℝ | u.1 ≠ 0 ∧ ‖u.1‖ < 2*R ∧ u.2 ∈ J} := by
    apply encode_contDiffOn
    apply hf.comp he.contDiffOn
    intro u hu
    exact ⟨hcyl u.1 u.2 (by linarith [hu.2.1]) hu.2.2,
      (embed_off_line_iff r u.1 u.2).mpr hu.1⟩
  have hBound : ∀ t ∈ J, BddAbove
      ((norm ∘ (fun a : ℂ => F (a,t))) '' (Metric.ball 0 (2*R) \ {0})) := by
    obtain ⟨C, hC⟩ := hbound
    intro t ht
    refine ⟨C, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    change ‖encode (f (embed r a t))‖ ≤ C
    rw [norm_encode]
    have har : ‖a‖ < 2*R := by simpa only [Metric.mem_ball, dist_zero_right] using ha.1
    exact hC _ (hcyl a t (by linarith) ht) ((embed_off_line_iff r a t).mpr ha.2)
  have hS : IsOpen {z : SpatialPoint | z ∈ U ∧ ¬ (z 0 = r ∧ z 1 = 0)} :=
    hU.inter (((isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_eq (continuous_apply 1) continuous_const)).isOpen_compl)
  have hEq : ∀ a : ℂ, ∀ t : ℝ, a ≠ 0 → ‖a‖ < 2*R → t ∈ J →
      (fderiv ℝ (fun w : ℂ => F (w,t)) a 1 +
        Complex.I * fderiv ℝ (fun w : ℂ => F (w,t)) a Complex.I) / 2 = q (a,t) := by
    intro a t ha har ht
    have hz := hcyl a t (by linarith) ht
    have hn := (embed_off_line_iff r a t).mpr ha
    have hfd := (hf.contDiffAt (hS.mem_nhds ⟨hz, hn⟩)).differentiableAt (by simp)
    change dbar (fun w => encode (f (embed r w t))) a = q (a,t)
    rw [encoded_forcing weight f c K r t a hfd (hrel _ hz hn), hqg a t har.le ht]
  obtain ⟨hGs, hGa, hGd⟩ :=
    KerRealInhomogeneousCircleCorrection851.filled_smooth_agrees_and_dbar
      R hR J hJ q F (3*R) (by positivity) hq hsupp hF hBound hEq
  refine ⟨R, hR, J, hJ, hpJ, hcyl,
    KerRealInhomogeneousCircleCorrection851.filled R q F, hGs, hGa, ?_⟩
  intro a t ha ht
  exact (hGd a t ha ht).trans (hqg a t (by linarith) ht)
end KerRealLocalEncodedExtension857
