import A1Geometry
noncomputable section
namespace KWA1GeometryInverse
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget KWA1PullbackJets
open KWAlignedAugmentedSource
local instance : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedSpace
open Set Filter
open scoped ContDiff Topology

private theorem scaled_amplitude (d : Data) (hd : ValidData d) (s : Amplitude) (y : ℝ) :
    amplitudeSize (d.heightCutoff y • s)≤amplitudeSize s := by
  have hh := hd.2.2.2.2.2.2.2.2.2.2 y
  simp only [amplitudeSize,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hh.1]
  nlinarith [abs_nonneg (s 0),abs_nonneg (s 1)]

private theorem inverse_formula (d : Data) (s : Amplitude) (p : Point)
    (hg : ValidGeometry d s)
    (ha : ValidGeometry d ((d.heightCutoff (p 3)) • s)) :
    Function.invFun (alignment d s) p =
      Function.invFun (collarMap d ((d.heightCutoff (p 3)) • s)) p := by
  apply hg.2.1.injective
  rw [Function.rightInverse_invFun hg.2.1.surjective]
  have hy := inverse_collarMap_height d ((d.heightCutoff (p 3)) • s) ha.1.surjective p
  change p=extendPoint (psi d (d.heightCutoff _ • s) (boundaryPoint _)) _
  rw [hy]
  simpa only [collarMap,hy] using (Function.rightInverse_invFun ha.1.surjective p).symm

theorem small_joint_alignment_inverse (d : Data) (hd : ValidData d) :
    ∃rho : ℝ, 0<rho ∧ ∀s : Amplitude, amplitudeSize s<rho → ∀p : Point,
      ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun z : Amplitude × Point => Function.invFun (alignment d z.1) z.2) (s,p) := by
  classical
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨ri,hri,hi⟩ := KWTargetJointInverse.small_joint_inverse d hd
  let rho := min rg ri
  refine ⟨rho,lt_min hrg hri,?_⟩
  intro s hs p
  have ha := scaled_amplitude d hd s (p 3)
  have hh := hd.2.2.2.2.2.2.2.2.1
  have hmap : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => (d.heightCutoff (z.2 3) • z.1,z.2)) :=
    (((hh.comp ((contDiff_apply ℝ ℝ 3).comp contDiff_snd)).smul contDiff_fst).prodMk contDiff_snd)
  have hc := (hi _ (ha.trans_lt (hs.trans_le (min_le_right _ _))) p).comp (s,p) hmap.contDiffAt
  apply hc.congr_of_eventuallyEq
  have ho : IsOpen {z : Amplitude × Point | amplitudeSize z.1<rho} := by
    apply isOpen_lt _ continuous_const
    exact ((continuous_apply 0).comp continuous_fst).abs.add
      (((continuous_apply 1).comp continuous_fst).abs)
  filter_upwards [ho.mem_nhds hs] with z hz
  exact (inverse_formula d z.1 z.2 (hg _ (hz.trans_le (min_le_left _ _))).1
    (hg _ ((scaled_amplitude d hd z.1 (z.2 3)).trans_lt (hz.trans_le (min_le_left _ _)))).1)


private theorem inverse_jacobian_smooth_at (d : Data) (s : Amplitude) (p : Point)
    (h : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => Function.invFun (alignment d z.1) z.2) (s,p)) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => jacobian (Function.invFun (alignment d z.1)) z.2) (s,p) := by
  have hc : ContDiffAt ℝ (∞ : WithTop ℕ∞)
    (fun q : (Amplitude × Point) × Point => Function.invFun (alignment d q.1.1) q.2) ((s,p),p) :=
    h.comp ((s,p),p) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hf : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => fderiv ℝ (Function.invFun (alignment d z.1)) z.2) (s,p) :=
    hc.fderiv contDiffAt_snd (by simp)
  apply contDiffAt_pi.mpr; intro j
  apply contDiffAt_pi.mpr; intro i
  exact (contDiff_apply ℝ ℝ j).contDiffAt.comp _ (hf.clm_apply contDiffAt_const)

private theorem inverse_jacobianJet_smooth_at (d : Data) (s : Amplitude) (p : Point)
    (h : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => Function.invFun (alignment d z.1) z.2) (s,p)) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => jacobianJet (Function.invFun (alignment d z.1)) z.2) (s,p) := by
  have hj := inverse_jacobian_smooth_at d s p h
  have hc : ContDiffAt ℝ (∞ : WithTop ℕ∞)
    (fun q : (Amplitude × Point) × Point => jacobian (Function.invFun (alignment d q.1.1)) q.2) ((s,p),p) :=
    hj.comp ((s,p),p) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hf : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => fderiv ℝ (jacobian (Function.invFun (alignment d z.1))) z.2) (s,p) :=
    hc.fderiv contDiffAt_snd (by simp)
  apply contDiffAt_pi.mpr; intro i
  exact hf.clm_apply contDiffAt_const

def matrixJet (d : Data) (s : Amplitude) (p : Point) :=
  (jacobian (alignment d s) p,
    jacobian (Function.invFun (alignment d s)) (alignment d s p),
    (p 3) • jacobianJet (Function.invFun (alignment d s)) (alignment d s p))

theorem small_matrixJet_smooth (d : Data) (hd : ValidData d) :
    ∃rho : ℝ, 0<rho ∧ ∀s : Amplitude, amplitudeSize s<rho → ∀p : Point,
      ContDiffAt ℝ (∞ : WithTop ℕ∞) (Function.uncurry (matrixJet d)) (s,p) := by
  obtain ⟨r,hr,hi⟩ := small_joint_alignment_inverse d hd
  refine ⟨r,hr,?_⟩
  intro s hs p
  have hF := KWA1Geometry.joint_alignment_smooth d hd
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞)
    (fun q : (Amplitude × Point) × Point => alignment d q.1.1 q.2) :=
    hF.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hf : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => fderiv ℝ (alignment d z.1) z.2) :=
    hc.fderiv contDiff_snd (by simp)
  have hj : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => jacobian (alignment d z.1) z.2) (s,p) := by
    apply contDiffAt_pi.mpr; intro j
    apply contDiffAt_pi.mpr; intro i
    exact (contDiff_apply ℝ ℝ j).contDiffAt.comp _ (hf.contDiffAt.clm_apply contDiffAt_const)
  have hg : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => (z.1,alignment d z.1 z.2)) (s,p) :=
    contDiffAt_fst.prodMk hF.contDiffAt
  have hk := (inverse_jacobian_smooth_at d s (alignment d s p) (hi s hs _)).comp (s,p) hg
  have hdk := (inverse_jacobianJet_smooth_at d s (alignment d s p) (hi s hs _)).comp (s,p) hg
  exact hj.prodMk (hk.prodMk (((contDiff_apply ℝ ℝ 3).contDiffAt.comp _ contDiffAt_snd).smul hdk))

theorem matrixJet_zero (d : Data) (p : Point) : matrixJet d 0 p=(1,1,0) := by
  have hi : Function.invFun (alignment d 0) = (id : Point→Point) := by
    rw [alignment_zero]
    funext q
    exact Function.leftInverse_invFun Function.injective_id q
  have hj : jacobian (id : Point→Point) = fun _=>1 := by
    funext q; ext i j
    simp [jacobian,coordinateVector,Matrix.one_apply,Pi.single_apply,eq_comm]
  have hdk : jacobianJet (id : Point→Point) p=0 := by
    have he : fderiv ℝ (jacobian (id : Point→Point)) p=0 := by
      rw [hj]
      exact congrFun (fderiv_const (1 : Matrix (Fin 4) (Fin 4) ℝ)) p
    ext axis i j
    simp [jacobianJet,he]
  unfold matrixJet
  rw [hi,alignment_zero]
  simp [hj,hdk]


private theorem norm_le_amplitude (s : Amplitude) : ‖s‖≤amplitudeSize s := by
  apply (pi_norm_le_iff_of_nonneg (by unfold amplitudeSize; positivity)).mpr
  intro i
  fin_cases i <;> simp only [Real.norm_eq_abs,amplitudeSize]
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)
private theorem amplitude_le_norm (s : Amplitude) : amplitudeSize s≤2*‖s‖ := by
  have h0 := norm_le_pi_norm s 0
  have h1 := norm_le_pi_norm s 1
  simp only [Real.norm_eq_abs] at h0 h1
  unfold amplitudeSize
  linarith

private theorem jacobian_near_id (F : Point→Point) (p : Point) (he : F =ᶠ[𝓝 p] id) :
    jacobian F =ᶠ[𝓝 p] (fun _=>1) := by
  filter_upwards [he.eventuallyEq_nhds] with q hq
  ext i j
  simp [jacobian,hq.fderiv_eq (𝕜:=ℝ),coordinateVector,Matrix.one_apply,Pi.single_apply,eq_comm]

theorem matrixJet_outside (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point)
    (hp : boundaryPoint p∉KWTargetBentSupport.window d ∨ 4*d.Y<p 3) :
    matrixJet d s p=(1,1,0) := by
  have he := KWA1Geometry.alignment_near_outside d hd s p hp
  have hv : alignment d s p=p := he.self_of_nhds
  have hi : Function.invFun (alignment d s) =ᶠ[𝓝 p] id := by
    filter_upwards [he] with q hq
    have hh := Function.leftInverse_invFun hg.2.1.injective q
    rwa [hq] at hh
  have hJ := jacobian_near_id _ p he
  have hK := jacobian_near_id _ p hi
  have hD : jacobianJet (Function.invFun (alignment d s)) p=0 := by
    have he := hK.fderiv_eq (𝕜:=ℝ)
    have hz : fderiv ℝ (fun _ : Point => (1 : Matrix (Fin 4) (Fin 4) ℝ)) p=0 :=
      congrFun (fderiv_const (1 : Matrix (Fin 4) (Fin 4) ℝ)) p
    rw [hz] at he
    ext axis i j
    simp [jacobianJet,he]
  simp [matrixJet,hv,hJ.self_of_nhds,hK.self_of_nhds,hD]

theorem uniform_matrix_bounds (d : Data) (hd : ValidData d) :
    ∃C : ℝ, 0≤C ∧ ∃rho : ℝ, 0<rho ∧ ∀s : Amplitude,
      amplitudeSize s<rho → ∀p : Point, 0<p 3 →
      ‖jacobian (alignment d s) p-1‖≤C*amplitudeSize s ∧
      ‖jacobian (Function.invFun (alignment d s)) (alignment d s p)-1‖≤C*amplitudeSize s ∧
      ‖(p 3) • jacobianJet (Function.invFun (alignment d s)) (alignment d s p)‖≤C*amplitudeSize s := by
  classical
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨r,hr,hsmooth⟩ := small_matrixJet_smooth d hd
  obtain ⟨C,hC,rr,hrr,hbound⟩ := KWA1Geometry.compact_parameter_package (matrixJet d)
    (KWA1Geometry.supportWindow d) (KWA1Geometry.supportWindow_compact d hd) (r/2) (by positivity)
    (by
      intro s hs p _
      apply hsmooth
      have ha:=amplitude_le_norm s
      linarith)
  refine ⟨C,hC,min rr rg,lt_min hrr hrg,?_⟩
  intro s hs p hp
  by_cases hk : p∈KWA1Geometry.supportWindow d
  · have hh := (hbound s ((norm_le_amplitude s).trans_lt (hs.trans_le (min_le_left _ _))) p hk).2.2
    rw [matrixJet_zero] at hh
    have hh' := norm_prod_le_iff.mp
      (hh.trans (mul_le_mul_of_nonneg_left (norm_le_amplitude s) hC))
    have hh'' := norm_prod_le_iff.mp hh'.2
    refine ⟨hh'.1,hh''.1,?_⟩
    have hz := hh''.2
    change ‖(p 3) • jacobianJet (Function.invFun (alignment d s)) (alignment d s p)-0‖≤_ at hz
    simpa only [sub_zero] using hz
  · have ho : boundaryPoint p∉KWTargetBentSupport.window d ∨ 4*d.Y<p 3 := by
      by_cases hq : boundaryPoint p∈KWTargetBentSupport.window d
      · right
        by_contra hn
        apply hk
        refine ⟨(boundaryPoint p,p 3),⟨hq,hp.le,le_of_not_gt hn⟩,?_⟩
        ext i; fin_cases i <;> rfl
      · exact Or.inl hq
    have he := matrixJet_outside d hd s (hg s (hs.trans_le (min_le_right _ _))).1 p ho
    have ha := congrArg Prod.fst he
    have hb := congrArg (fun z=>z.2.1) he
    have hc := congrArg (fun z=>z.2.2) he
    change jacobian (alignment d s) p=1 at ha
    change jacobian (Function.invFun (alignment d s)) (alignment d s p)=1 at hb
    change (p 3) • jacobianJet (Function.invFun (alignment d s)) (alignment d s p)=0 at hc
    rw [ha,hb,hc,sub_self,norm_zero,norm_zero]
    have hn : 0≤C*amplitudeSize s := mul_nonneg hC (by unfold amplitudeSize; positivity)
    exact ⟨hn,hn,hn⟩


/-- The closed high plateau includes its endpoint; continuity supplies the
endpoint from the literal open plateau identity. -/
theorem high_inverse_derivative_zero (d : Data) (hd : ValidData d) :
    ∃rho : ℝ, 0<rho ∧ ∀s : Amplitude, amplitudeSize s<rho → ∀p : Point,
      4*d.Y≤p 3 → jacobianJet (Function.invFun (alignment d s)) (alignment d s p)=0 := by
  classical
  obtain ⟨r,hr,hh⟩ := small_matrixJet_smooth d hd
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨min r rg,lt_min hr hrg,?_⟩
  intro s hs p hp
  have hc : Continuous (matrixJet d s) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact ((hh s (hs.trans_le (min_le_left _ _)) q).comp q
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
  have hu : Continuous (fun t : ℝ => Function.update p 3 t) :=
    continuous_const.update 3 continuous_id
  have he : EqOn (fun t : ℝ=>matrixJet d s (Function.update p 3 t))
      (fun _=>(1,1,0)) (Ioi (4*d.Y)) := by
    intro t ht
    exact matrixJet_outside d hd s (hg s (hs.trans_le (min_le_right _ _))).1 _
      (Or.inr (by simpa using ht))
  have h := he.closure (hc.comp hu) continuous_const (by simpa only [closure_Ioi] using hp)
  simp only [Function.update_eq_self] at h
  have hz := congrArg (fun z=>z.2.2) h
  change (p 3) • jacobianJet (Function.invFun (alignment d s)) (alignment d s p)=0 at hz
  have hy : p 3≠0 := by
    have hY := hd.2.2.2.2.1
    linarith
  exact (smul_eq_zero.mp hz).resolve_left hy

/-- Convenient matrix norm consequence; the bound remains on the actual inverse Jacobian. -/
theorem inverse_norm_bound (d : Data) (hd : ValidData d) :
    ∃C : ℝ, 0≤C ∧ ∃rho : ℝ, 0<rho ∧ ∀s : Amplitude,
      amplitudeSize s<rho → ∀p : Point, 0<p 3 →
      ‖jacobian (Function.invFun (alignment d s)) (alignment d s p)‖≤1+C*amplitudeSize s := by
  obtain ⟨C,hC,r,hr,hb⟩ := uniform_matrix_bounds d hd
  refine ⟨C,hC,r,hr,?_⟩
  intro s hs p hp
  have hk := (hb s hs p hp).2.1
  calc
    _≤‖jacobian (Function.invFun (alignment d s)) (alignment d s p)-1‖+‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ :=
      by
        have he : jacobian (Function.invFun (alignment d s)) (alignment d s p)=
          (jacobian (Function.invFun (alignment d s)) (alignment d s p)-1)+1 := by abel
        conv_lhs => rw [he]
        exact norm_add_le _ _
    _≤C*amplitudeSize s+1 := add_le_add hk (by simp)
    _=1+C*amplitudeSize s := add_comm _ _

end KWA1GeometryInverse
