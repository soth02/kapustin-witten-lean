import Input1Case3Rows
set_option autoImplicit false
noncomputable section
open Filter KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1StepBSectors
open Input1Case2Calculus Input1Case2Gauge Input1Case2Quotient Input1StepAProjection Input1Case3Rows
open scoped ContDiff Topology
namespace Input1Case3First

theorem posNhds (q : Space) (hq : 0 < q 2) : {x : Space | 0 < x 2} ∈ 𝓝 q :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous).mem_nhds hq
theorem nzNhds (q : Space) (hz : horizontal q ≠ 0) : ∀ᶠ x in 𝓝 q, horizontal x ≠ 0 :=
  (isOpen_ne_fun z_smooth.continuous continuous_const).mem_nhds hz

theorem smooth_at (psi : Space → V) (q : Space) (hd : ContDiffAt ℝ ∞ psi q) (hz : horizontal q ≠ 0) :
    ContDiffAt ℝ ∞ (qfun psi) q := by
  have hZ : ContDiffAt ℝ ∞ (fun x => 2*z2 x) q := contDiffAt_const.mul z2_smooth.contDiffAt
  have hn : 2*z2 q ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hz)
  have hi : ContDiffAt ℂ ∞ (fun z : ℂ => z⁻¹) (2*z2 q) := contDiffAt_id.inv hn
  have hir := hi.restrict_scalars ℝ
  change ContDiffAt ℝ ∞ (fun x => M x * O (psi x) / (2*z2 x)) q
  simp only [← O_eq,div_eq_mul_inv]
  exact (M_smooth.contDiffAt.mul (Input1Case23Vertical.middleAmplitude.contDiff.contDiffAt.comp q hd)).mul (hir.comp q hZ)

theorem numerator (psi : Space → V) (q : Space) (hz : horizontal q ≠ 0) :
    z2 q * qfun psi q = M q * O (psi q) / 2 := by
  unfold qfun; field_simp [show z2 q ≠ 0 from pow_ne_zero 2 hz]; ring

theorem recover_o (psi : Space → V) (q : Space) (hq : 0 < q 2) (hz : horizontal q ≠ 0) :
    O (psi q) = 2 * phi q * qfun psi q := by
  have nz : M q ≠ 0 := by
    have hQ : modelQ q ≠ 0 := ne_of_gt (by unfold modelQ; positivity)
    simp [M,hq.ne',hQ]
  apply mul_left_cancel₀ nz
  calc
    M q * O (psi q) = 2 * (z2 q * qfun psi q) := by rw [numerator _ _ hz]; ring
    _ = M q * (2 * phi q * qfun psi q) := by rw [← denominator q hq]; ring

theorem first (psi : Space → V) (q : Space) (hq : 0 < q 2) (hz : horizontal q ≠ 0)
    (hs : ContDiffAt ℝ ∞ psi q) (hXi : Xi2 psi q = 0) (hP : ∀ x : Space, 0 < x 2 → P27 (psi x) = 0) :
    D 2 (qfun psi) q + 2 * alpha q * qfun psi q = -2 * betam (psi q) ∧
    covPlus (qfun psi) q = (-2*Complex.I) * bm (psi q) := by
  let o := fun x => Input1Case23Vertical.middleAmplitude (psi x)
  let u := qfun psi
  have hd := hs.differentiableAt (by simp)
  have ho : DifferentiableAt ℝ o q := Input1Case23Vertical.middleAmplitude.differentiableAt.comp q hd
  have hu : DifferentiableAt ℝ u q := (smooth_at psi q hs hz).differentiableAt (by simp)
  have hm := M_smooth.differentiable (by simp) q
  have hZ := z2_smooth.differentiable (by simp) q
  have germ : (fun x => z2 x * u x) =ᶠ[𝓝 q] fun x => ((1/2:ℂ)*M x)*o x := by
    filter_upwards [nzNhds q hz] with x hx
    rw [show u x = qfun psi x by rfl,numerator _ _ hx]
    simp only [o,O_eq]; ring
  have vline : D 2 o q = -4 * phi q * betam (psi q) := by
    simpa only [o,D,O_eq,O,betam] using (Input1Case23Vertical.amplitudes_vertical psi q hq hd hXi hP).2
  have hline : Dplus o q = -4 * Complex.I * phi q * bm (psi q) := by
    have row := b4_row psi q (hP q hq) (Input1Case23Vertical.slot_jets psi q hq hd hP 2)
    rw [hXi, show test 0 = 0 from (by simp [test])] at row
    dsimp only at row
    change D 0 (fun x => Input1Case23Vertical.middleAmplitude (psi x)) q +
      Complex.I * D 1 (fun x => Input1Case23Vertical.middleAmplitude (psi x)) q = _
    rw [D_clm hd, D_clm hd, O_eq,O_eq]
    linear_combination -row
  have ht := D_germ 2 germ
  have hh := plus_germ germ
  have hc : DifferentiableAt ℝ (fun _ : Space => (1/2:ℂ)) q := differentiableAt_const _
  have zc j : D j (fun _ : Space => (1/2:ℂ)) q = 0 := by simp [D]
  have zp : Dplus (fun _ : Space => (1/2:ℂ)) q = 0 := by simp only [Dplus,zc,mul_zero,add_zero]
  rw [D_mul _ hZ hu,D_mul _ (hc.mul hm) ho,D_mul _ hc hm,zc,(z2_flat q).1,vline] at ht
  rw [Dplus_mul hZ hu,Dplus_mul (hc.mul hm) ho,Dplus_mul hc hm,zp,(z2_flat q).2,hline] at hh
  have nz : z2 q ≠ 0 := pow_ne_zero 2 hz
  obtain ⟨vt,vh⟩ := cancellations q hq
  have zz := denominator q hq
  have n := numerator psi q hz
  rw [← O_eq] at n
  change z2 q * u q = M q * o q / 2 at n
  change D 2 M q + M q * (2*alpha q) = 0 at vt
  constructor
  · apply mul_left_cancel₀ nz
    change z2 q * (D 2 u q + 2 * alpha q * u q) = _
    linear_combination (norm := ring) ht + (o q/2)*vt + (2*alpha q)*n - (2*betam (psi q))*zz
  · apply mul_left_cancel₀ nz
    have hol (k : Space) : covPlus u k = Dplus u k + (2*Complex.I*Aplus k)*u k := by
      simp only [covPlus,cov,Dplus,coeff,Aplus,A]; ring
    rw [hol]
    linear_combination (norm := ring) hh + (o q/2)*vh + (2*Complex.I*Aplus q)*n - (2*Complex.I*bm (psi q))*zz

theorem recover (psi : Space → V) (q : Space) (hq : 0 < q 2) (hz : horizontal q ≠ 0)
    (hs : ContDiffAt ℝ ∞ psi q) (hXi : Xi2 psi q = 0) (hP : ∀ x : Space, 0 < x 2 → P27 (psi x) = 0)
    (hu : qfun psi =ᶠ[𝓝 q] fun _ => 0) : sector3 (psi q) = 0 := by
  obtain ⟨ht,hh⟩ := first psi q hq hz hs hXi hP
  have deg (j : Fin 3) : D j (qfun psi) q = 0 := by simpa [D] using D_germ j hu
  have here := hu.eq_of_nhds
  have hol := recover_o psi q hq hz
  simp only [covPlus,cov,deg,here,mul_zero,zero_add,add_zero] at ht hh hol
  have bzero : bm (psi q) = 0 := (mul_eq_zero.mp hh.symm).resolve_left (by norm_num)
  have bezero : betam (psi q) = 0 := (mul_eq_zero.mp ht.symm).resolve_left (by norm_num)
  exact Prod.ext bzero (Prod.ext bezero hol)

end Input1Case3First
