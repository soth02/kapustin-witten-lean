import TaperedDomain
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Actual derivatives and supersolution bound for a tapered scalar collar
barrier. No unknown scalar regularity, PDE, boundary limit, or comparison
principle is supplied as a hidden premise. -/
noncomputable section
namespace KWTaperedBarrier
open KWCoordinateLaplacian
open Filter
open scoped Topology

abbrev ell (x0 w0 r : ℝ) (p : Point) : ℝ :=
  KWTaperedDomain.ell r x0 w0 p

def barrier (x0 w0 r A beta : ℝ) (p : Point) : ℝ :=
  A*p.2.2^beta*(ell x0 w0 r p)^(-beta)

private theorem scaled_power_jets (f g : ℝ → ℝ) (a h K b : ℝ)
    (hlocal : ∀ᶠ t in 𝓝 a, HasDerivAt f (g t) t)
    (hg : HasDerivAt g h a) (hp : 0 < f a) :
    SliceRegular1 (fun t => K*(f t)^b) a ∧
      deriv (deriv (fun t => K*(f t)^b)) a =
        K*(b*(b-1)*(f a)^(b-2)*(g a)^2+b*(f a)^(b-1)*h) := by
  have hf := hlocal.self_of_nhds
  have hpos : ∀ᶠ t in 𝓝 a, 0 < f t := hf.continuousAt.eventually (lt_mem_nhds hp)
  have hfirst : ∀ᶠ t in 𝓝 a, HasDerivAt (fun t => K*(f t)^b)
      (K*(g t*b*(f t)^(b-1))) t := by
    filter_upwards [hlocal,hpos] with t ht hpt
    exact (ht.rpow_const (Or.inl (ne_of_gt hpt))).const_mul K
  have hsecond : HasDerivAt (fun t => K*(g t*b*(f t)^(b-1)))
      (K*(b*(b-1)*(f a)^(b-2)*(g a)^2+b*(f a)^(b-1)*h)) a := by
    convert ((hg.mul_const b).mul (hf.rpow_const (p := b-1)
      (Or.inl (ne_of_gt hp)))).const_mul K using 1
    ring_nf
  exact ⟨sliceRegular1_of_jets _ _ _ _ hfirst hsecond,
    (hsecond.congr_of_eventuallyEq (hfirst.mono fun t ht => ht.deriv)).deriv⟩

private theorem first_x (x0 w0 r : ℝ) (p : Point) (hr : r ≠ 0) :
    HasDerivAt (xSlice (ell x0 w0 r) p) (-(p.1-x0)/r) p.1 := by
  convert (((((hasDerivAt_id p.1).sub_const x0).pow 2).const_sub (r^2)).sub_const
    ((p.2.1-w0)^2)).div_const (2*r) using 1
  dsimp
  field_simp
  ring

private theorem first_w (x0 w0 r : ℝ) (p : Point) (hr : r ≠ 0) :
    HasDerivAt (wSlice (ell x0 w0 r) p) (-(p.2.1-w0)/r) p.2.1 := by
  convert ((((hasDerivAt_id p.2.1).sub_const w0).pow 2).const_sub
    (r^2-(p.1-x0)^2)).div_const (2*r) using 1
  dsimp
  field_simp
  ring

private theorem derivative_linear (x0 r a : ℝ) :
    HasDerivAt (fun t : ℝ => -(t-x0)/r) (-1/r) a := by
  simpa using (((hasDerivAt_id a).sub_const x0).neg.div_const r)

theorem quotient_eq (x0 w0 r A beta : ℝ) (p : Point)
    (hy : 0 < p.2.2) (he : 0 < ell x0 w0 r p) :
    barrier x0 w0 r A beta p = A*(p.2.2/ell x0 w0 r p)^beta := by
  rw [barrier,Real.div_rpow hy.le he.le,Real.rpow_neg he.le]
  ring

theorem continuousAt_barrier (x0 w0 r A beta : ℝ) (p : Point)
    (hy : 0 < p.2.2) (he : 0 < ell x0 w0 r p) :
    ContinuousAt (barrier x0 w0 r A beta) p := by
  have hell : Continuous (ell x0 w0 r) := by simpa only [ell] using KWTaperedDomain.ell_continuous r x0 w0
  exact (continuousAt_const.mul (continuous_snd.snd.continuousAt.rpow_const
    (Or.inl (ne_of_gt hy)))).mul (hell.continuousAt.rpow_const (Or.inl (ne_of_gt he)))

theorem barrier_nonnegative (x0 w0 r A beta : ℝ) (p : Point)
    (hA : 0 ≤ A) (hy : 0 < p.2.2) (he : 0 < ell x0 w0 r p) :
    0 ≤ barrier x0 w0 r A beta p := by
  exact mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hy.le _)) (Real.rpow_nonneg he.le _)

/-- The squared planar gradient bound uses the actual derivatives computed
above: ell_x=-(x-x0)/r and ell_w=-(w-w0)/r. -/
private theorem ell_geometry (x0 w0 r : ℝ) (p : Point) (hr : 0 < r)
    (he : 0 < ell x0 w0 r p) :
    ell x0 w0 r p ≤ r/2 ∧
      ((p.1-x0)^2+(p.2.1-w0)^2)/r^2 ≤ 1 := by
  have hden : 0 < 2*r := by positivity
  have hinside : 0 < r^2-(p.1-x0)^2-(p.2.1-w0)^2 :=
    by have hh := (lt_div_iff₀ hden).mp he; nlinarith
  constructor
  · apply (div_le_iff₀ hden).mpr
    nlinarith [sq_nonneg (p.1-x0),sq_nonneg (p.2.1-w0)]
  · apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
    linarith

theorem regular_laplacian (x0 w0 r A beta : ℝ) (p : Point)
    (hr : 0 < r) (hy : 0 < p.2.2) (he : 0 < ell x0 w0 r p) :
    SliceRegular (barrier x0 w0 r A beta) p ∧
    laplacian (barrier x0 w0 r A beta) p =
      A*p.2.2^beta*(beta*(beta+1)*(ell x0 w0 r p)^(-beta-2)*
        (((p.1-x0)^2+(p.2.1-w0)^2)/r^2)+
        (2*beta/r)*(ell x0 w0 r p)^(-beta-1))+
      A*beta*(beta-1)*p.2.2^(beta-2)*(ell x0 w0 r p)^(-beta) := by
  have hxl : ∀ᶠ t in 𝓝 p.1, HasDerivAt (xSlice (ell x0 w0 r) p) (-(t-x0)/r) t :=
    Eventually.of_forall fun t => first_x x0 w0 r (t,p.2.1,p.2.2) (ne_of_gt hr)
  have hwl : ∀ᶠ t in 𝓝 p.2.1, HasDerivAt (wSlice (ell x0 w0 r) p) (-(t-w0)/r) t :=
    Eventually.of_forall fun t => first_w x0 w0 r (p.1,t,p.2.2) (ne_of_gt hr)
  have hx := scaled_power_jets _ _ p.1 (-1/r) (A*p.2.2^beta) (-beta)
    hxl (derivative_linear x0 r p.1) he
  have hw := scaled_power_jets _ _ p.2.1 (-1/r) (A*p.2.2^beta) (-beta)
    hwl (derivative_linear w0 r p.2.1) he
  have hyl : ∀ᶠ t in 𝓝 p.2.2, HasDerivAt (fun t : ℝ => t) 1 t :=
    Eventually.of_forall hasDerivAt_id
  have hyv := scaled_power_jets _ _ p.2.2 0 (A*(ell x0 w0 r p)^(-beta)) beta
    hyl (hasDerivAt_const p.2.2 (1:ℝ)) hy
  have hyeq : ySlice (barrier x0 w0 r A beta) p =
      (fun t : ℝ => A*(ell x0 w0 r p)^(-beta)*t^beta) := by
    funext t
    dsimp [ySlice,barrier,ell,KWTaperedDomain.ell]
    ring
  constructor
  · exact ⟨hx.1,hw.1,hyeq ▸ hyv.1⟩
  · unfold laplacian
    change deriv (deriv (fun t => (A*p.2.2^beta)*(xSlice (ell x0 w0 r) p t)^(-beta))) p.1 +
      deriv (deriv (fun t => (A*p.2.2^beta)*(wSlice (ell x0 w0 r) p t)^(-beta))) p.2.1+_= _
    rw [hx.2,hw.2,hyeq,hyv.2]
    dsimp only [xSlice,wSlice]
    ring

private theorem power_split_two (x b : ℝ) (hx : 0 < x) :
    x^b = x^(b-2)*x^2 := by
  have hb : b=(b-2)+(2:ℝ) := by ring
  conv_lhs => rw [hb,Real.rpow_add hx]
  norm_num

private theorem laplacian_factored (x0 w0 r A beta : ℝ) (p : Point)
    (hr : 0 < r) (hy : 0 < p.2.2) (he : 0 < ell x0 w0 r p) :
    laplacian (barrier x0 w0 r A beta) p =
      A*p.2.2^(beta-2)*(ell x0 w0 r p)^(-beta)*
      (beta*(beta-1)+beta*(beta+1)*(p.2.2/ell x0 w0 r p)^2*
        (((p.1-x0)^2+(p.2.1-w0)^2)/r^2)+
        2*beta*(p.2.2/ell x0 w0 r p)^2*(ell x0 w0 r p/r)) := by
  rw [(regular_laplacian x0 w0 r A beta p hr hy he).2]
  have h1 := Real.rpow_sub_one (ne_of_gt he) (-beta)
  have h2 : (ell x0 w0 r p)^(-beta-2)=(ell x0 w0 r p)^(-beta)/(ell x0 w0 r p)^2 := by
    rw [Real.rpow_sub he,Real.rpow_two]
  rw [h1,h2,power_split_two p.2.2 beta hy]
  field_simp
  ring

/-- The exact second derivatives imply the coefficient bound, including
the top face y=c ell. The planar geometry supplies the beta(beta+2) term. -/
theorem laplacian_bound (x0 w0 r A beta c : ℝ) (p : Point)
    (hr : 0 < r) (hA : 0 ≤ A) (hb : 1 < beta)
    (hy : 0 < p.2.2) (he : 0 < ell x0 w0 r p)
    (hthin : p.2.2 ≤ c*ell x0 w0 r p) :
    laplacian (barrier x0 w0 r A beta) p ≤
      A*p.2.2^(beta-2)*(ell x0 w0 r p)^(-beta)*
        (beta*(beta-1)+beta*(beta+2)*c^2) := by
  have hgeometry := ell_geometry x0 w0 r p hr he
  have hsigpos : 0 < p.2.2/ell x0 w0 r p := div_pos hy he
  have hsig : p.2.2/ell x0 w0 r p ≤ c := (div_le_iff₀ he).mpr hthin
  have hsig2 : (p.2.2/ell x0 w0 r p)^2 ≤ c^2 :=
    pow_le_pow_left₀ hsigpos.le hsig 2
  have hb0 : 0 ≤ beta := by linarith
  have hb1 : 0 ≤ beta*(beta+1) := by positivity
  have helr : ell x0 w0 r p/r ≤ 1/2 := by
    apply (div_le_iff₀ hr).mpr
    nlinarith [hgeometry.1]
  have hterm1 : beta*(beta+1)*(p.2.2/ell x0 w0 r p)^2*
      (((p.1-x0)^2+(p.2.1-w0)^2)/r^2) ≤ beta*(beta+1)*c^2 := by
    calc
      _ ≤ beta*(beta+1)*(p.2.2/ell x0 w0 r p)^2 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hgeometry.2
          (mul_nonneg hb1 (sq_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left hsig2 hb1
  have hterm2 : 2*beta*(p.2.2/ell x0 w0 r p)^2*(ell x0 w0 r p/r) ≤ beta*c^2 := by
    calc
      _ ≤ 2*beta*(p.2.2/ell x0 w0 r p)^2*(1/2) :=
        mul_le_mul_of_nonneg_left helr (by positivity)
      _ = beta*(p.2.2/ell x0 w0 r p)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsig2 hb0
  rw [laplacian_factored x0 w0 r A beta p hr hy he]
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hy.le _)) (Real.rpow_nonneg he.le _))
  nlinarith

/-- A free pointwise coefficient q above m gives an actual supersolution;
neither q nor the barrier Laplacian is supplied as an assumed derivative. -/
theorem supersolution (x0 w0 r A beta c q m : ℝ) (p : Point)
    (hr : 0 < r) (hA : 0 ≤ A) (hb : 1 < beta)
    (hy : 0 < p.2.2) (he : 0 < ell x0 w0 r p)
    (hthin : p.2.2 ≤ c*ell x0 w0 r p)
    (hqm : m ≤ q) (hm : beta*(beta-1)+beta*(beta+2)*c^2 ≤ m) :
    0 ≤ -laplacian (barrier x0 w0 r A beta) p+
      (q/p.2.2^2)*barrier x0 w0 r A beta p := by
  have hbound := laplacian_bound x0 w0 r A beta c p hr hA hb hy he hthin
  have hfactor : 0 ≤ A*p.2.2^(beta-2)*(ell x0 w0 r p)^(-beta) :=
    mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hy.le _)) (Real.rpow_nonneg he.le _)
  have hcoeff := mul_le_mul_of_nonneg_left (hm.trans hqm) hfactor
  have heq : (q/p.2.2^2)*barrier x0 w0 r A beta p =
      (A*p.2.2^(beta-2)*(ell x0 w0 r p)^(-beta))*q := by
    rw [barrier,power_split_two p.2.2 beta hy]
    field_simp
    ring
  rw [heq]
  linarith

end KWTaperedBarrier
