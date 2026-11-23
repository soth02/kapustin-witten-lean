import MinimumTarget
import PhysicalComparison
import FinitePunctureComparison
import ScalarResponse

/-! Actual ordinary scalar remainder equation. All boundary and rate estimates
remain open; only the supplied scalar PDE and interior smoothness are used. -/
noncomputable section
namespace KWTargetOrdinaryScalar
open KWCoordinateLaplacian KWTargetApproximation KWMinimumTarget
open Set Filter
open scoped Topology ContDiff

def planarSquare (a : ℝ) (p : Point) : ℝ := (p.1-a)^2+p.2.1^2
def planarLog (a : ℝ) (p : Point) : ℝ := Real.log (planarSquare a p)
def logHeight (p : Point) : ℝ := Real.log p.2.2
def reference (a : ℝ) (p : Point) : ℝ :=
  logHeight p+(1/2:ℝ)*(planarLog a p+planarLog (-a) p)
def remainder (d : Data) (p : Point) : ℝ := d.scalar p-reference d.a p
def collar (a : ℝ) : Set Point :=
  {p | 0<p.2.2 ∧ 0<planarSquare a p ∧ 0<planarSquare (-a) p}

private theorem first_square (a x w : ℝ) :
    HasDerivAt (fun t => (t-a)^2+w^2) (2*(x-a)) x := by
  simpa using (((hasDerivAt_id x).sub_const a).pow 2).add_const (w^2)
private theorem second_square (a x : ℝ) :
    HasDerivAt (fun t:ℝ => 2*(t-a)) 2 x := by
  simpa using ((hasDerivAt_id x).sub_const a).const_mul 2

private theorem square_local (a x w : ℝ) (hp : 0<(x-a)^2+w^2) :
    ∀ᶠ t in 𝓝 x, HasDerivAt (fun t => (t-a)^2+w^2) (2*(t-a)) t ∧
      (t-a)^2+w^2 ≠ 0 := by
  have hc : Continuous (fun t:ℝ => (t-a)^2+w^2) := by fun_prop
  have he := hc.continuousAt.eventually (eventually_ne_nhds (ne_of_gt hp))
  exact he.mono (fun t ht => ⟨first_square a t w,ht⟩)

theorem planar_log_regular_harmonic (a : ℝ) (p : Point) (hp : 0<planarSquare a p) :
    SliceRegular (planarLog a) p ∧ laplacian (planarLog a) p=0 := by
  rcases p with ⟨x,w,y⟩
  have hp' : 0<(w-0)^2+(x-a)^2 := by simpa [planarSquare,add_comm] using hp
  have hx := square_local a x w hp
  have hw := square_local 0 w (x-a) hp'
  have hrx := KWPhysicalComparison.sliceRegular1_log_of_jets _ _ _ _ hx (second_square a x)
  have hrw := KWPhysicalComparison.sliceRegular1_log_of_jets _ _ _ _ hw (second_square 0 w)
  have hdx := KWLogResidual.deriv_deriv_log _ _ _ _ hx (second_square a x)
  have hdw := KWLogResidual.deriv_deriv_log _ _ _ _ hw (second_square 0 w)
  have he : (fun t:ℝ => Real.log ((t-0)^2+(x-a)^2)) =
      (fun t:ℝ => Real.log ((x-a)^2+t^2)) := by funext t; simp [add_comm]
  rw [he] at hrw hdw
  constructor
  · refine ⟨hrx,hrw,?_⟩
    change SliceRegular1 (fun _ : ℝ => Real.log ((x-a)^2+w^2)) y
    exact sliceRegular1_of_jets _ (fun _=>0) y 0
      (Eventually.of_forall (fun t=>hasDerivAt_const t _)) (hasDerivAt_const y 0)
  · change deriv (deriv (fun t=>Real.log ((t-a)^2+w^2))) x +
      deriv (deriv (fun t=>Real.log ((x-a)^2+t^2))) w+
      deriv (deriv (fun _ : ℝ => Real.log ((x-a)^2+w^2))) y=0
    rw [hdx,hdw]
    field_simp
    ring

theorem log_height_regular_laplacian (p : Point) (hy : 0<p.2.2) :
    SliceRegular logHeight p ∧ laplacian logHeight p= -1/p.2.2^2 := by
  have hl : ∀ᶠ t in 𝓝 p.2.2, HasDerivAt (fun t:ℝ=>t) 1 t ∧ t≠0 :=
    (eventually_ne_nhds (ne_of_gt hy)).mono (fun t ht=>⟨hasDerivAt_id t,ht⟩)
  have hreg := KWPhysicalComparison.sliceRegular1_log_of_jets _ _ _ _ hl (hasDerivAt_const p.2.2 1)
  constructor
  · refine ⟨?_,?_,hreg⟩ <;>
      change SliceRegular1 (fun _ : ℝ => Real.log p.2.2) _ <;>
      exact sliceRegular1_of_jets _ (fun _=>0) _ 0
        (Eventually.of_forall (fun t=>hasDerivAt_const t _)) (hasDerivAt_const _ 0)
  · have hd := KWLogResidual.deriv_deriv_log _ _ _ _ hl (hasDerivAt_const p.2.2 1)
    change deriv (deriv (fun _:ℝ=>Real.log p.2.2)) p.1 +
      deriv (deriv (fun _:ℝ=>Real.log p.2.2)) p.2.1 + deriv (deriv Real.log) p.2.2 = _
    simpa using hd

theorem reference_regular_laplacian (a : ℝ) (p : Point) (hp : p∈collar a) :
    SliceRegular (reference a) p ∧ laplacian (reference a) p= -1/p.2.2^2 := by
  have hh := log_height_regular_laplacian p hp.1
  have h1 := planar_log_regular_harmonic a p hp.2.1
  have h2 := planar_log_regular_harmonic (-a) p hp.2.2
  have hs := sliceRegular_add h1.1 h2.1
  have hc := KWFinitePunctureComparison.scaled_regular_laplacian
    (fun q=>planarLog a q+planarLog (-a) q) p (1/2) hs
  exact ⟨sliceRegular_add hh.1 hc.1,by
    change laplacian (fun q=>logHeight q+(1/2:ℝ)*(planarLog a q+planarLog (-a) q)) p=_
    rw [laplacian_add hh.1 hc.1,hh.2,hc.2,laplacian_add h1.1 h2.1,h1.2,h2.2]
    ring⟩

private theorem modulus_formula (d : Data) (p : Point) :
    boundaryModulus d ![0,p.1,p.2.1] =
      Real.sqrt (planarSquare d.a p*planarSquare (-d.a) p) := by
  unfold boundaryModulus
  congr 1
  simp [Pr,Pi,roots,KWScalarCoordinateBridge.polyRe,KWScalarCoordinateBridge.polyIm,
    KWComplexRootPotential.polynomial,KWComplexRootPotential.factor,extendPoint,planarSquare]
  ring

theorem reference_eq_target_log (d : Data) (p : Point) (hp : p∈collar d.a) :
    reference d.a p=Real.log (p.2.2*boundaryModulus d ![0,p.1,p.2.1]) := by
  rw [modulus_formula,Real.log_mul (ne_of_gt hp.1)
    (ne_of_gt (Real.sqrt_pos.mpr (mul_pos hp.2.1 hp.2.2))),
    Real.log_sqrt (mul_pos hp.2.1 hp.2.2).le,
    Real.log_mul (ne_of_gt hp.2.1) (ne_of_gt hp.2.2)]
  simp [reference,logHeight,planarLog]
  ring

theorem remainder_eq_target (d : Data) (p : Point) (hp : p∈collar d.a) :
    remainder d p = U d ![0,p.1,p.2.1,p.2.2]-
      Real.log (p.2.2*boundaryModulus d ![0,p.1,p.2.1]) := by
  rw [remainder,reference_eq_target_log d p hp]
  rfl

private theorem sliceRegular1_C2 (f : ℝ → ℝ) (t : ℝ) (hf : ContDiffAt ℝ 2 f t) :
    SliceRegular1 f t := by
  constructor
  · exact (hf.eventually (by norm_num)).mono (fun x hx=>hx.differentiableAt (by norm_num))
  · have hd : ContDiffAt ℝ 1 (fderiv ℝ f) t := hf.fderiv_right (by norm_num)
    have hh := hd.differentiableAt (by norm_num)
    exact hh.clm_apply (differentiableAt_const 1)

private theorem scalar_regular (d : Data) (hs : ScalarSmooth d) (p : Point)
    (hy : 0<p.2.2) : SliceRegular d.scalar p := by
  have ho : IsOpen scalarHalfSpace := isOpen_lt continuous_const (by fun_prop)
  have hc : ContDiffAt ℝ 2 d.scalar p :=
    (hs.contDiffAt (ho.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨sliceRegular1_C2 _ _ ?_,sliceRegular1_C2 _ _ ?_,sliceRegular1_C2 _ _ ?_⟩
  · exact hc.comp p.1 (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))
  · exact hc.comp p.2.1 (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  · exact hc.comp p.2.2 (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

private theorem potential_formula (d : Data) (p : Point) :
    KWPolynomialKWReconstruction.potential (roots d) p =
      planarSquare d.a p*planarSquare (-d.a) p := by
  simp [KWPolynomialKWReconstruction.potential,KWPhysicalJetGeometry.planarPotential,
    roots,planarSquare,Fin.prod_univ_succ]

private theorem reference_exp (d : Data) (p : Point) (hp : p∈collar d.a) :
    KWPolynomialKWReconstruction.potential (roots d) p*Real.exp (-2*reference d.a p)=1/p.2.2^2 := by
  rw [reference_eq_target_log d p hp,modulus_formula,
    KWLogResidual.exp_neg_two_log _ (mul_pos hp.1 (Real.sqrt_pos.mpr (mul_pos hp.2.1 hp.2.2))),
    potential_formula,mul_pow,Real.sq_sqrt (mul_pos hp.2.1 hp.2.2).le]
  field_simp [ne_of_gt hp.1,ne_of_gt hp.2.1,ne_of_gt hp.2.2]
  ring

/-- Actual ordinary remainder PDE; coefficient positivity follows separately.
No boundary estimate is used to justify differentiation. -/
theorem remainder_equation (d : Data) (hs : ScalarSmooth d) (heq : S1 d)
    (p : Point) (hp : p∈collar d.a) :
    SliceRegular (remainder d) p ∧
      laplacian (remainder d) p =
        KWScalarResponse.response (remainder d p)*remainder d p/p.2.2^2 := by
  have hu := scalar_regular d hs p hp.1
  have hr := reference_regular_laplacian d.a p hp
  have he := heq p hp.1
  have hex : Real.exp (-2*d.scalar p)=
      Real.exp (-2*reference d.a p)*Real.exp (-2*remainder d p) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [remainder]
    ring
  refine ⟨sliceRegular_sub hu hr.1,?_⟩
  change laplacian (fun q=>d.scalar q-reference d.a q) p=_
  rw [laplacian_sub hu hr.1,hr.2]
  change laplacian d.scalar p+_*_=0 at he
  rw [hex,← mul_assoc,reference_exp d p hp] at he
  rw [KWScalarResponse.response_mul]
  rw [sub_div]
  simp only [div_eq_mul_inv] at *
  nlinarith

def coefficient (d : Data) (p : Point) : ℝ :=
  KWScalarResponse.response (remainder d p)/p.2.2^2

theorem coefficient_positive (d : Data) (p : Point) (hp : p∈collar d.a) :
    0<coefficient d p :=
  div_pos (KWScalarResponse.positive _) (sq_pos_of_pos hp.1)

theorem remainder_operator (d : Data) (hs : ScalarSmooth d) (heq : S1 d)
    (p : Point) (hp : p∈collar d.a) :
    -laplacian (remainder d) p+coefficient d p*remainder d p=0 := by
  rw [(remainder_equation d hs heq p hp).2]
  dsimp [coefficient]
  ring

theorem collar_open (a : ℝ) : IsOpen (collar a) := by
  change IsOpen ({p : Point | 0<p.2.2} ∩ ({p : Point | 0<planarSquare a p} ∩ {p : Point | 0<planarSquare (-a) p}))
  exact (isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_lt continuous_const (by unfold planarSquare; fun_prop)).inter
      (isOpen_lt continuous_const (by unfold planarSquare; fun_prop)))

theorem remainder_continuousOn (d : Data) (hs : ScalarSmooth d) :
    ContinuousOn (remainder d) (collar d.a) := by
  have hu : ContinuousOn d.scalar (collar d.a) :=
    hs.continuousOn.mono (fun p hp=>hp.1)
  apply hu.sub
  intro p hp
  have hh : ContinuousAt logHeight p :=
    (continuous_snd.snd.continuousAt).log (ne_of_gt hp.1)
  have h1 : ContinuousAt (planarLog d.a) p :=
    (show Continuous (planarSquare d.a) by unfold planarSquare; fun_prop).continuousAt.log (ne_of_gt hp.2.1)
  have h2 : ContinuousAt (planarLog (-d.a)) p :=
    (show Continuous (planarSquare (-d.a)) by unfold planarSquare; fun_prop).continuousAt.log (ne_of_gt hp.2.2)
  exact (hh.add ((h1.add h2).const_mul (1/2))).continuousWithinAt

end KWTargetOrdinaryScalar
