import Input1Case2Rows
import Input1Case2Gauge
import Input1Case23Vertical
set_option autoImplicit false
noncomputable section
open Filter KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1StepAProjection
open Input1Case2Quotient Input1Case2Rows Input1Case2Calculus Input1Case2Gauge
open scoped ContDiff Topology
namespace Input1Case2Equation

private theorem posNhds (q : Space) (hq : 0 < q 2) : {x : Space | 0 < x 2} ∈ 𝓝 q :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous).mem_nhds hq
private theorem nzNhds (q : Space) (hz : horizontal q ≠ 0) : ∀ᶠ x in 𝓝 q, horizontal x ≠ 0 :=
  (isOpen_ne_fun z_smooth.continuous continuous_const).mem_nhds hz

theorem smooth_at (psi : Space → V) (q : Space) (hd : ContDiffAt ℝ ∞ psi q) (hz : horizontal q ≠ 0) :
    ContDiffAt ℝ ∞ (quotient psi) q := by
  change ContDiffAt ℝ ∞ (fun x : Space => (x 2 : ℂ) * factor x * (Input1StepBSectors.sector2 (psi x)).2.2) q
  simp only [← amplitude_eq]
  exact (((Complex.ofRealCLM.comp (EuclideanSpace.proj (2 : Fin 3))).contDiff.contDiffAt).mul
    (factor_smooth q hz)).mul (amplitude.contDiff.contDiffAt.comp q hd)

theorem first (psi : Space → V) (q : Space) (hq : 0 < q 2) (hz : horizontal q ≠ 0)
    (hs : ContDiffAt ℝ ∞ psi q) (hXi : Xi2 psi q = 0) (hP : ∀ x : Space, 0 < x 2 → P27 (psi x) = 0) :
    D 2 (quotient psi) q = 2 * beta0 (psi q) ∧ Dplus (quotient psi) q = (2*Complex.I) * b0 (psi q) := by
  let o := fun x => amplitude (psi x)
  let u := quotient psi
  have hd := hs.differentiableAt (by simp)
  have ho : DifferentiableAt ℝ o q := amplitude.differentiableAt.comp q hd
  have hu : DifferentiableAt ℝ u q := (smooth_at psi q hs hz).differentiableAt (by simp)
  have hm := M_smooth.differentiable (by simp) q
  have hZ := z2_smooth.differentiable (by simp) q
  have germ : (fun x => z2 x * u x) =ᶠ[𝓝 q] fun x => M x * o x := by
    filter_upwards [nzNhds q hz] with x hx
    simpa only [u,o,amplitude_eq] using numerator psi x hx
  have vline : D 2 o q = (2 * (modelHiggs q 2 2 : ℂ)) * o q + 2 * phi q * beta0 (psi q) := by
    simpa only [o,D,amplitude_eq,beta0] using (Input1Case23Vertical.amplitudes_vertical psi q hq hd hXi hP).1
  have hline : Dplus o q = 2 * Complex.I * Aplus q * o q + 2 * Complex.I * phi q * b0 (psi q) := by
    have row := b4_row psi q (hP q hq) (Input1Case23Vertical.slot_jets psi q hq hd hP 2)
    rw [hXi] at row
    have tzero : test 0 = 0 := by simp [test]
    rw [tzero] at row
    dsimp only at row
    simp only [Dplus, o, D_clm hd, Aplus]
    simp only [amplitude_eq]
    unfold O at row
    linear_combination -row
  have ht := D_germ 2 germ
  have hh := plus_germ germ
  rw [D_mul _ hZ hu,D_mul _ hm ho,(z2_flat q).1,zero_mul,zero_add] at ht
  rw [Dplus_mul hZ hu,Dplus_mul hm ho,(z2_flat q).2,zero_mul,zero_add] at hh
  have nz : z2 q ≠ 0 := pow_ne_zero 2 hz
  obtain ⟨vt,vh⟩ := cancellations q hq
  have zz := denominator q hq
  constructor
  · apply mul_left_cancel₀ nz
    change z2 q * D 2 u q = _
    rw [ht,vline]
    linear_combination (norm := ring) (o q) * vt + (2 * beta0 (psi q)) * zz
  · apply mul_left_cancel₀ nz
    change z2 q * Dplus u q = _
    rw [hh,hline]
    linear_combination (norm := ring) (o q) * vh + (2 * Complex.I * b0 (psi q)) * zz

/-- The Case-2 scalar equation on the punctured upper cone follows from the original
Cartesian Xi2 and the vanishing Step A rows. The factor 8 multiplies the squared
norm of the scalar coefficient of e₊, whose Hermitian squared norm is 2. -/
theorem residual (psi : Space → V) (hs : ContDiffOn ℝ ∞ psi {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 psi x = 0)
    (hP : ∀ x : Space, 0 < x 2 → P27 (psi x) = 0)
    (q : Space) (hq : 0 < q 2) (hz : horizontal q ≠ 0) :
    -lap (quotient psi) q + 8 * (Complex.normSq (phi q) : ℂ) * quotient psi q = 0 := by
  have hg : ∀ᶠ x in 𝓝 q, D 2 (quotient psi) x = 2 * beta0 (psi x) ∧
      Dplus (quotient psi) x = (2*Complex.I) * b0 (psi x) := by
    filter_upwards [show ∀ᶠ x : Space in 𝓝 q, 0 < x 2 from posNhds q hq, nzNhds q hz] with x hx hnx
    exact first psi x hx hnx (hs.contDiffAt (posNhds x hx)) (hXi _ hx) hP
  have hd := (hs.contDiffAt (posNhds q hq)).differentiableAt (by simp)
  have hu := smooth_at psi q (hs.contDiffAt (posNhds q hq)) hz
  have hB : DifferentiableAt ℝ (fun x => b0 (psi x)) q := by
    simp only [← b0_eq]; exact (scalar 0 1).differentiableAt.comp q hd
  have hV : DifferentiableAt ℝ (fun x => beta0 (psi x)) q := by
    simp only [← beta0_eq]; exact (scalar 6 3).differentiableAt.comp q hd
  have hL := lap_of_first hu hB hV (hg.mono fun _ h => h.1) (hg.mono fun _ h => h.2)
  have hrow := b2_row psi q
  rw [hXi q hq] at hrow
  have vz : beta0 0 = 0 := by rw [← beta0_eq,map_zero]
  rw [vz] at hrow
  dsimp only at hrow
  simp only [← b0_eq,← beta0_eq, D_clm hd] at hL hrow
  rw [hL, Complex.normSq_eq_conj_mul_self]
  have hO := recover_off_axis psi q hq hz
  change phi q * quotient psi q = O (psi q) at hO
  rw [← hO] at hrow
  linear_combination (norm := ring) 2 * hrow

end Input1Case2Equation
#print axioms Input1Case2Equation.first
#print axioms Input1Case2Equation.residual
