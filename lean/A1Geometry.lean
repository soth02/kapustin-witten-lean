import A1ActualCoefficients
import BentSupport
import OrdinaryGeometryBounds
import JointInverse

noncomputable section
namespace KWA1Geometry
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget KWA1PullbackJets
open Set Filter
open scoped Topology
open scoped ContDiff

theorem compact_parameter_package {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Amplitude → Point → E) (K : Set Point) (hK : IsCompact K)
    (rho : ℝ) (hrho : 0<rho)
    (hf : ∀s:Amplitude, ‖s‖<rho → ∀p∈K,
      ContDiffAt ℝ (∞ : WithTop ℕ∞) (Function.uncurry f) (s,p)) :
    ∃C:ℝ, 0≤C ∧ ∃r:ℝ, 0<r ∧ ∀s:Amplitude, ‖s‖<r → ∀p∈K,
      ‖f s p‖≤C ∧ ‖fderiv ℝ (fun a=>f a p) s‖≤C ∧
        ‖f s p-f 0 p‖≤C*‖s‖ := by
  let r := rho/2
  have hr : 0<r := by dsimp [r]; positivity
  have hrr : r<rho := by dsimp [r]; linarith
  have hder (z : Amplitude × Point) (hs : ‖z.1‖≤r) (hp : z.2∈K) :
      ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun z : Amplitude × Point => fderiv ℝ (fun s => f s z.2) z.1) z := by
    have hh := hf z.1 (hs.trans_lt hrr) z.2 hp
    have hc : ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun q : (Amplitude × Point) × Amplitude => f q.2 q.1.2) (z,z.1) :=
      hh.comp (z,z.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
    exact hc.fderiv contDiffAt_fst (by simp)
  have hc : ContinuousOn (fun z : Amplitude × Point =>
      (f z.1 z.2,fderiv ℝ (fun s => f s z.2) z.1))
        (Metric.closedBall (0:Amplitude) r ×ˢ K) := by
    intro z hz
    have hs : ‖z.1‖≤r := by simpa [Metric.mem_closedBall,dist_zero_right] using hz.1
    exact (((hf z.1 (hs.trans_lt hrr) z.2 hz.2).continuousAt).prodMk
      (hder z hs hz.2).continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Amplitude) r |>.prod hK).exists_bound_of_continuousOn hc
  have hbnd (a : Amplitude) (ha : a∈Metric.closedBall (0:Amplitude) r) (p : Point) (hp : p∈K) :
      ‖f a p‖≤max B 0 ∧ ‖fderiv ℝ (fun s=>f s p) a‖≤max B 0 := by
    exact norm_prod_le_iff.mp ((hB (a,p) ⟨ha,hp⟩).trans (le_max_left _ _))
  refine ⟨max B 0,le_max_right _ _,r,hr,?_⟩
  intro s hs p hp
  have hsm : s∈Metric.closedBall (0:Amplitude) r := by
    simpa [Metric.mem_closedBall,dist_zero_right] using hs.le
  refine ⟨(hbnd s hsm p hp).1,(hbnd s hsm p hp).2,?_⟩
  have hdiff (a : Amplitude) (ha : a∈Metric.closedBall (0:Amplitude) r) :
      DifferentiableAt ℝ (fun s => f s p) a := by
    have ha' : ‖a‖≤r := by simpa [Metric.mem_closedBall,dist_zero_right] using ha
    exact ((hf a (ha'.trans_lt hrr) p hp).comp a
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hh := (convex_closedBall (0:Amplitude) r).norm_image_sub_le_of_norm_fderiv_le
    hdiff (fun a ha=>(hbnd a ha p hp).2) (Metric.mem_closedBall_self hr.le) hsm
  simpa using hh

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


theorem joint_alignment_smooth (d : Data) (hd : ValidData d) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => alignment d z.1 z.2) := by
  have hh := hd.2.2.2.2.2.2.2.2.1
  have hb : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => boundaryPoint z.2) := by
    apply contDiff_pi.mpr
    intro i; fin_cases i
    · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point => z.2 0)
      exact (contDiff_apply ℝ ℝ 0).comp contDiff_snd
    · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point => z.2 1)
      exact (contDiff_apply ℝ ℝ 1).comp contDiff_snd
    · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point => z.2 2)
      exact (contDiff_apply ℝ ℝ 2).comp contDiff_snd
  have h := (KWTargetBentSmoothness.joint_psi_smooth d hd).comp
    (((hh.comp ((contDiff_apply ℝ ℝ 3).comp contDiff_snd)).smul contDiff_fst).prodMk hb)
  apply contDiff_pi.mpr
  intro i; fin_cases i
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point => psi d (d.heightCutoff (z.2 3) • z.1) (boundaryPoint z.2) 0)
    exact (contDiff_apply ℝ ℝ 0).comp h
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point => psi d (d.heightCutoff (z.2 3) • z.1) (boundaryPoint z.2) 1)
    exact (contDiff_apply ℝ ℝ 1).comp h
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point => psi d (d.heightCutoff (z.2 3) • z.1) (boundaryPoint z.2) 2)
    exact (contDiff_apply ℝ ℝ 2).comp h
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point => z.2 3)
    exact (contDiff_apply ℝ ℝ 3).comp contDiff_snd

def forwardJet (d : Data) (s : Amplitude) (p : Point) :=
  (fderiv ℝ (alignment d s) p,
    fderiv ℝ (fun p => fderiv ℝ (alignment d s) p) p)

theorem forwardJet_smooth (d : Data) (hd : ValidData d) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry (forwardJet d)) := by
  have h := joint_alignment_smooth d hd
  have h1 : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => fderiv ℝ (alignment d z.1) z.2) := by
    have hc : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : (Amplitude × Point) × Point => alignment d q.1.1 q.2) :=
      h.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact hc.fderiv contDiff_snd (by simp)
  have h2 : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => fderiv ℝ (fun p => fderiv ℝ (alignment d z.1) p) z.2) := by
    have hc : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : (Amplitude × Point) × Point => fderiv ℝ (alignment d q.1.1) q.2) :=
      h1.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact hc.fderiv contDiff_snd (by simp)
  exact h1.prodMk h2

theorem compact_forward_bounds (d : Data) (hd : ValidData d)
    (K : Set Point) (hK : IsCompact K) :
    ∃C : ℝ, 0≤C ∧ ∃rho : ℝ, 0<rho ∧ ∀s : Amplitude,
      amplitudeSize s<rho → ∀p∈K,
      ‖fderiv ℝ (alignment d s) p - ContinuousLinearMap.id ℝ Point‖≤C*amplitudeSize s ∧
      ‖fderiv ℝ (fun q => fderiv ℝ (alignment d s) q) p‖≤C*amplitudeSize s := by
  obtain ⟨C,hC,r,hr,hb⟩ := compact_parameter_package (forwardJet d) K hK 1 (by norm_num)
    (fun s _ p _ => (forwardJet_smooth d hd).contDiffAt)
  refine ⟨C,hC,r,hr,?_⟩
  intro s hs p hp
  have h := (hb s ((norm_le_amplitude s).trans_lt hs) p hp).2.2
  have hz : forwardJet d 0 p = (ContinuousLinearMap.id ℝ Point,0) := by
    simp [forwardJet,alignment_zero]
  rw [hz] at h
  have hh := norm_prod_le_iff.mp (h.trans (mul_le_mul_of_nonneg_left (norm_le_amplitude s) hC))
  change ‖fderiv ℝ (alignment d s) p - ContinuousLinearMap.id ℝ Point‖≤_ ∧
    ‖fderiv ℝ (fun q=>fderiv ℝ (alignment d s) q) p - 0‖≤_ at hh
  refine ⟨hh.1,?_⟩
  have he : fderiv ℝ (fun q=>fderiv ℝ (alignment d s) q) p - 0 =
      fderiv ℝ (fun q=>fderiv ℝ (alignment d s) q) p := by
    ext v w i
    simp
  rw [he] at hh
  exact hh.2


def supportWindow (d : Data) : Set Point :=
  (fun z : BoundaryPoint × ℝ => extendPoint z.1 z.2) ''
    (KWTargetBentSupport.window d ×ˢ Icc 0 (4*d.Y))

theorem supportWindow_compact (d : Data) (hd : ValidData d) :
    IsCompact (supportWindow d) := by
  apply ((KWTargetBentSupport.window_compact d hd).prod isCompact_Icc).image
  apply continuous_pi; intro i; fin_cases i
  · change Continuous (fun z : BoundaryPoint × ℝ => z.1 0)
    exact (continuous_apply 0).comp continuous_fst
  · change Continuous (fun z : BoundaryPoint × ℝ => z.1 1)
    exact (continuous_apply 1).comp continuous_fst
  · change Continuous (fun z : BoundaryPoint × ℝ => z.1 2)
    exact (continuous_apply 2).comp continuous_fst
  · change Continuous (fun z : BoundaryPoint × ℝ => z.2)
    exact continuous_snd

theorem alignment_outside (d : Data) (hd : ValidData d) (s : Amplitude)
    (p : Point) (hp : boundaryPoint p∉KWTargetBentSupport.window d ∨ 4*d.Y≤p 3) :
    alignment d s p=p := by
  rcases hp with hp|hp
  · have he := sub_eq_zero.mp (KWTargetBentSupport.displacement_zero_outside d hd
      ((d.heightCutoff (p 3)) • s) (boundaryPoint p) hp)
    unfold alignment
    rw [he]
    ext i; fin_cases i <;> rfl
  · have he := (hd.2.2.2.2.2.2.2.2.2.2 (p 3)).2.2.2 hp
    simp only [alignment,he,zero_smul,psi_zero]
    ext i; fin_cases i <;> rfl

theorem alignment_near_outside (d : Data) (hd : ValidData d) (s : Amplitude)
    (p : Point) (hp : boundaryPoint p∉KWTargetBentSupport.window d ∨ 4*d.Y<p 3) :
    alignment d s =ᶠ[𝓝 p] id := by
  have ho : IsOpen {q : Point | boundaryPoint q∉KWTargetBentSupport.window d ∨ 4*d.Y<q 3} := by
    apply IsOpen.union
    · apply (KWTargetBentSupport.window_compact d hd).isClosed.isOpen_compl.preimage
      apply continuous_pi; intro i; fin_cases i <;> exact continuous_apply _
    · exact isOpen_lt continuous_const (continuous_apply 3)
  filter_upwards [ho.mem_nhds hp] with q hq
  exact alignment_outside d hd s q (hq.imp_right le_of_lt)

private theorem forwardJet_near_id (d : Data) (s : Amplitude) (p : Point)
    (he : alignment d s =ᶠ[𝓝 p] id) :
    forwardJet d s p = (ContinuousLinearMap.id ℝ Point,0) := by
  have h1 := he.fderiv_eq (𝕜:=ℝ)
  have h2 := (he.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)
  simp only [fderiv_id] at h1 h2
  have hz : fderiv ℝ (fderiv ℝ (id : Point→Point)) p=0 := by
    have he : fderiv ℝ (id : Point→Point) = fun _=>ContinuousLinearMap.id ℝ Point := by
      funext q
      exact fderiv_id
    rw [he]
    exact congrFun (fderiv_const (ContinuousLinearMap.id ℝ Point)) p
  simp only [forwardJet,h1,h2,hz]

theorem uniform_forward_bounds (d : Data) (hd : ValidData d) :
    ∃C : ℝ, 0≤C ∧ ∃rho : ℝ, 0<rho ∧ ∀s : Amplitude,
      amplitudeSize s<rho → ∀p : Point, 0<p 3 →
      ‖fderiv ℝ (alignment d s) p - ContinuousLinearMap.id ℝ Point‖≤C*amplitudeSize s ∧
      ‖fderiv ℝ (fun q => fderiv ℝ (alignment d s) q) p‖≤C*amplitudeSize s := by
  obtain ⟨C,hC,r,hr,hb⟩ := compact_forward_bounds d hd (supportWindow d) (supportWindow_compact d hd)
  refine ⟨C,hC,r,hr,?_⟩
  intro s hs p hp
  by_cases hk : p∈supportWindow d
  · exact hb s hs p hk
  · have ho : boundaryPoint p∉KWTargetBentSupport.window d ∨ 4*d.Y<p 3 := by
      by_cases hq : boundaryPoint p∈KWTargetBentSupport.window d
      · right
        by_contra hn
        apply hk
        refine ⟨(boundaryPoint p,p 3),⟨hq,hp.le,le_of_not_gt hn⟩,?_⟩
        ext i; fin_cases i <;> rfl
      · exact Or.inl hq
    have he := forwardJet_near_id d s p (alignment_near_outside d hd s p ho)
    have hnon : 0≤C*amplitudeSize s := mul_nonneg hC (by unfold amplitudeSize; positivity)
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change fderiv ℝ (alignment d s) p=ContinuousLinearMap.id ℝ Point at h1
    change fderiv ℝ (fun q => fderiv ℝ (alignment d s) q) p=0 at h2
    constructor
    · rw [h1,sub_self,norm_zero]
      exact hnon
    · rw [h2]
      exact (show ‖(0 : Point →L[ℝ] (Point →L[ℝ] Point))‖=0 from @norm_zero (Point →L[ℝ] (Point →L[ℝ] Point)) inferInstance).le.trans hnon

end KWA1Geometry
