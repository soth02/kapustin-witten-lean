import RadialClosure719

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialClose719
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Set Filter
open scoped ContDiff Topology

theorem frame_closed (e : ℝ) {f : Field} (hf : IsRadialTest f) :
    IsRadialTest (fun q => frame e q (f q)) := by
  refine ⟨frame_smooth e hf.1, hf.2.1.mono ?_, ?_⟩
  · intro q hq
    by_contra hz
    have hz : f q = 0 := not_ne_iff.mp hz
    exact hq (by simp only [hz, frame_zero])
  · apply Set.Subset.trans (closure_minimal ?_ (isClosed_tsupport f)) hf.2.2
    intro q hq
    apply subset_closure
    intro hz
    exact hq (by simp only [hz, frame_zero])

theorem U2_closed {f : Field} (hf : IsRadialTest f) : IsRadialTest (U2 f) :=
  invR_closed (frame_closed 1 hf)

theorem Uinv2_closed {f : Field} (hf : IsRadialTest f) : IsRadialTest (Uinv2 f) :=
  invR_closed (frame_closed (-1) hf)

noncomputable def UTest (f : RadialTest) : RadialTest := ⟨U2 f.val, U2_closed f.property⟩
noncomputable def UinvTest (f : RadialTest) : RadialTest := ⟨Uinv2 f.val, Uinv2_closed f.property⟩

theorem smooth_coordinates {F : Space → V} {q : Space}
    (h : ∀ k : Fin 8 × Fin 3, ContDiffAt ℝ ∞ (fun x => F x k) q) :
    ContDiffAt ℝ ∞ F q := by
  exact (EuclideanSpace.equiv (Fin 8 × Fin 3) ℝ).symm.contDiff.contDiffAt.comp q
    (contDiffAt_pi.mpr h)

theorem diagonalAd_smooth_at {a : Space → Space} {v : Field} {q : Space}
    (ha : ContDiffAt ℝ ∞ a q) (hv : ContDiffAt ℝ ∞ v q) :
    ContDiffAt ℝ ∞ (fun x => diagonalAd (a x) (v x)) q := by
  apply smooth_coordinates
  intro k
  have hac (i : Fin 3) : ContDiffAt ℝ ∞ (fun x => a x i) q :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt.comp q ha
  have hvc (i : Fin 3) : ContDiffAt ℝ ∞ (fun x => v x (k.1,i)) q :=
    (EuclideanSpace.proj (k.1,i) : V →L[ℝ] ℝ).contDiff.contDiffAt.comp q hv
  rcases k with ⟨r,j⟩
  fin_cases j <;> dsimp [diagonalAd, taubesBracket] <;>
    exact (((hac _).mul (hvc _)).sub ((hac _).mul (hvc _))).const_smul (-2 : ℝ)

theorem modelQ_pos_source {q : Space} (hq : 0 < q 2) : 0 < modelQ q := by
  unfold modelQ
  nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_pos_of_pos hq]

theorem coordinate_smooth (i : Fin 3) : ContDiff ℝ ∞ (fun q : Space => q i) :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff

theorem modelQ_smooth : ContDiff ℝ ∞ modelQ :=
  ((coordinate_smooth 0).pow 2 |>.add ((coordinate_smooth 1).pow 2)).add
    (contDiff_const.mul ((coordinate_smooth 2).pow 2))

theorem connection_smooth_at {q : Space} (hq : 0 < q 2) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun x => modelConnection x i) q := by
  have hd : ContDiffAt ℝ ∞ (fun x : Space => (modelQ x)⁻¹) q :=
    modelQ_smooth.contDiffAt.inv (modelQ_pos_source hq).ne'
  fin_cases i
  · exact (((coordinate_smooth 1).contDiffAt.neg.mul hd).smul contDiffAt_const)
  · exact (((coordinate_smooth 0).contDiffAt.mul hd).smul contDiffAt_const)
  · change ContDiffAt ℝ ∞ (fun _ : Space => (0 : ℝ) • sigma 2) q
    exact contDiffAt_const

theorem higgs_smooth_at {q : Space} (hq : 0 < q 2) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun x => modelHiggs x i) q := by
  have hc (j : Fin 3) := (coordinate_smooth j).contDiffAt (x := q)
  have hd : ContDiffAt ℝ ∞ (fun x : Space => (2*x 2*modelQ x)⁻¹) q :=
    ((contDiffAt_const.mul (hc 2)).mul modelQ_smooth.contDiffAt).inv
      (mul_ne_zero (mul_ne_zero (by norm_num) hq.ne') (modelQ_pos_source hq).ne')
  have hA : ContDiffAt ℝ ∞ (fun x : Space => (x 0^2-x 1^2)/(2*x 2*modelQ x)) q :=
    by simpa only [div_eq_mul_inv] using (((hc 0).pow 2).sub ((hc 1).pow 2)).mul hd
  have hB : ContDiffAt ℝ ∞ (fun x : Space => (2*x 0*x 1)/(2*x 2*modelQ x)) q :=
    by simpa only [div_eq_mul_inv] using ((contDiffAt_const.mul (hc 0)).mul (hc 1)).mul hd
  have hC : ContDiffAt ℝ ∞
      (fun x : Space => (x 0^2+x 1^2+4*x 2^2)/(2*x 2*modelQ x)) q :=
    by simpa only [div_eq_mul_inv] using
      ((((hc 0).pow 2).add ((hc 1).pow 2)).add
        (contDiffAt_const.mul ((hc 2).pow 2))).mul hd
  fin_cases i
  · exact (hA.neg.smul contDiffAt_const).sub (hB.smul contDiffAt_const)
  · exact (hB.smul contDiffAt_const).sub (hA.smul contDiffAt_const)
  · exact hC.neg.smul contDiffAt_const

theorem derivative_closed (i : Fin 3) {f : Field} (hf : IsRadialTest f) :
    IsRadialTest (fun q => fderiv ℝ f q (sigma i)) := by
  apply test_of_local hf
  · intro q hq
    simp only [fderiv_of_not_mem_tsupport ℝ hq, ContinuousLinearMap.zero_apply]
  · intro q _
    exact (hf.1.fderiv_right (by simp)).contDiffAt.clm_apply contDiffAt_const

theorem bracket_closed {f : Field} (hf : IsRadialTest f) (a : Space → Space)
    (ha : ∀ q ∈ sourceDomain, ContDiffAt ℝ ∞ a q) :
    IsRadialTest (fun q => diagonalAd (a q) (f q)) := by
  apply test_of_local hf
  · intro q hq
    have hz : f q = 0 := by
      by_contra hn
      exact hq (subset_closure hn)
    rw [hz]
    ext ⟨r,j⟩; fin_cases j <;> simp [diagonalAd, taubesBracket]
  · intro q hq
    exact diagonalAd_smooth_at (ha q (hf.2.2 hq)) hf.1.contDiffAt

theorem add_closed {f g : Field} (hf : IsRadialTest f) (hg : IsRadialTest g) :
    IsRadialTest (f + g) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  exact tsupport_add.trans (union_subset hf.2.2 hg.2.2)

theorem linear_closed (L : V →L[ℝ] V) {f : Field} (hf : IsRadialTest f) :
    IsRadialTest (fun q => L (f q)) := by
  apply test_of_local hf
  · intro q hq
    have hz : f q = 0 := by
      by_contra hn
      exact hq (subset_closure hn)
    rw [hz, map_zero]
  · intro q _
    exact L.contDiff.contDiffAt.comp q hf.1.contDiffAt

theorem nablaCartesian_closed (i : Fin 3) {f : Field} (hf : IsRadialTest f) :
    IsRadialTest (fun q => nablaCartesian f q i) :=
  add_closed (derivative_closed i hf)
    (bracket_closed hf (fun q => modelConnection q i) (fun q hq => connection_smooth_at hq i))

theorem Xi2_closed {f : Field} (hf : IsRadialTest f) : IsRadialTest (Xi2 f) := by
  have hH (i : Fin 3) := bracket_closed hf (fun q => modelHiggs q i)
    (fun q hq => higgs_smooth_at hq i)
  exact add_closed (add_closed (add_closed (add_closed (add_closed
    (nablaCartesian_closed 2 hf) (linear_closed gamma1 (nablaCartesian_closed 0 hf)))
    (linear_closed gamma2 (nablaCartesian_closed 1 hf)))
    (linear_closed rho1 (hH 0))) (linear_closed rho2 (hH 1))) (linear_closed rho3 (hH 2))

noncomputable def XiTest (f : RadialTest) : RadialTest := ⟨Xi2 f.val, Xi2_closed f.property⟩

theorem scalar_closed {f : Field} (hf : IsRadialTest f) (a : Space → ℝ)
    (ha : ∀ q ∈ sourceDomain, ContDiffAt ℝ ∞ a q) :
    IsRadialTest (fun q => a q • f q) := by
  apply test_of_local hf
  · intro q hq
    have hz : f q = 0 := by
      by_contra hn
      exact hq (subset_closure hn)
    rw [hz, smul_zero]
  · intro q hq
    exact (ha q (hf.2.2 hq)).smul hf.1.contDiffAt

theorem tangentDerivative_closed (i : Fin 3) {f : Field} (hf : IsRadialTest f) :
    IsRadialTest (fun q => fderiv ℝ f q (radialTangent q i)) := by
  apply test_of_local hf
  · intro q hq
    simp only [fderiv_of_not_mem_tsupport ℝ hq, ContinuousLinearMap.zero_apply]
  · intro q hq
    have hn : ContDiffAt ℝ ∞ (fun x : Space => ‖x‖) q :=
      contDiffAt_norm ℝ (support_point_ne_zero hf hq)
    have hv : ContDiffAt ℝ ∞ (fun x : Space => radialTangent x i) q := by
      exact contDiffAt_const.sub (((coordinate_smooth i).contDiffAt.div (hn.pow 2)
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (support_point_ne_zero hf hq)))).smul contDiffAt_id)
    exact (hf.1.fderiv_right (by simp)).contDiffAt.clm_apply hv

theorem nablaRadialTangent_closed (i : Fin 3) {f : Field} (hf : IsRadialTest f) :
    IsRadialTest (fun q => nablaRadialTangent f q i) :=
  add_closed (tangentDerivative_closed i hf)
    (bracket_closed hf (fun q => modelConnection q i) (fun q hq => connection_smooth_at hq i))

theorem angularAtRadius_closed {f : Field} (hf : IsRadialTest f) :
    IsRadialTest (angularAtRadius f) := by
  have hH (i : Fin 3) := bracket_closed hf (fun q => modelHiggs q i)
    (fun q hq => higgs_smooth_at hq i)
  apply scalar_closed (add_closed (add_closed (add_closed (add_closed (add_closed
    (nablaRadialTangent_closed 2 hf) (linear_closed gamma1 (nablaRadialTangent_closed 0 hf)))
    (linear_closed gamma2 (nablaRadialTangent_closed 1 hf)))
    (linear_closed rho1 (hH 0))) (linear_closed rho2 (hH 1))) (linear_closed rho3 (hH 2)))
    (fun q => ‖q‖)
  intro q hq
  exact contDiffAt_norm ℝ (fun hz => source_no_origin (hz ▸ hq))

theorem OmegaRadial2_closed {f : Field} (hf : IsRadialTest f) :
    IsRadialTest (OmegaRadial2 f) := angularAtRadius_closed (Uinv2_closed hf)

noncomputable def OmegaTest (f : RadialTest) : RadialTest :=
  ⟨OmegaRadial2 f.val, OmegaRadial2_closed f.property⟩

theorem OmegaTest_witness : IsRadialTest (OmegaRadial2 radialTestWitness.val) :=
  OmegaRadial2_closed radialTestWitness.property

end KWKerRealRadialClose719
