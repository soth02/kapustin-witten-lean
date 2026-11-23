import Input3MovingFirstDiff
import Input3GradientMass
open GmOffDiagSym159 GmAffineEntrySumNorm1301 GmOffDiagOverlap159 Input3SeparatedKernel Input3UniformModes Input3GradientSynthesis
set_option autoImplicit false
noncomputable section
namespace Input3MovingGradientSquares

theorem raw : ∃ B : ℝ, 0<B ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 →
    y≠s → ∀ k l : Fin 24,
    (∑' n, ‖v j n*coeff i y s n k l‖^2)≤B*(min y s)^2*(|y-s|⁻¹)^7 := by
  obtain ⟨A,hA,H⟩ := Input3MovingEnvelope.raw
  obtain ⟨D,hD,K⟩ := Input3MovingMass.exp_squares
  refine ⟨D*(8*A)^2,by positivity,?_⟩
  intro i j y s hy hy4 hs hs4 hn k l
  let d := |y-s|
  let m := min y s
  have hd : 0<d := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hm : 0<m := lt_min hy hs
  have hd4 : d≤4 := abs_le.mpr ⟨by linarith,by linarith⟩
  let Z := 8*A*m*(d⁻¹)^2
  have hZ : 0<Z := by dsimp only [Z]; positivity
  apply (K d Z hd hd4 hZ.le _ (fun n => ⟨norm_nonneg (v j n*coeff i y s n k l),?_⟩)).2.trans_eq
  · change D*(8*A*m*(d⁻¹)^2)^2*(d⁻¹)^3=D*(8*A)^2*m^2*(d⁻¹)^7
    ring
  · let L := lam n
    have hL : 0≤L := Real.sqrt_nonneg _
    have hv : ‖v j n‖≤L := by simpa [v,norm_mul,Complex.norm_real,Real.norm_eq_abs] using Input3HRGuard.abs_xi_le_lam244 n j
    have h := (entry_le _ k l).trans (H i y s hy hy4 hs hs4 hn n)
    have hnum : L*d≤8*Real.exp (L*d*3/16) := by linarith [Real.add_one_le_exp (L*d*3/16),mul_nonneg hL hd.le]
    have he : Real.exp (L*d*3/16)*Real.exp (-(L*d)/4)=Real.exp (-(L*d)/16) := by rw [←Real.exp_add]; congr 1; ring
    rw [norm_mul]
    apply (mul_le_mul hv h (norm_nonneg _) hL).trans
    have h' : L≤8*Real.exp (L*d*3/16)/d := (le_div_iff₀ hd).2 hnum
    change L*(A*(m/d)*Real.exp (-(L*d)/4))≤Z*Real.exp (-(L*d)/16)
    apply (mul_le_mul_of_nonneg_right h' (by positivity)).trans_eq
    rw [←he]; dsimp only [Z]; ring

attribute [local irreducible] Input3SeparatedKernel.coeff GmOffDiagSym159.lam

theorem diff2 : ∃ B : ℝ, 0<B ∧ ∀ (i : Fin 5) (j u : Fin 3) (y s : ℝ), 0<y → y<4 → 0<s → s<4 →
    y≠s → ∀ k l : Fin 24,
    (∑' n, ‖(diff u)^[2] (fun n => v j n*coeff i y s n k l) n‖^2)≤
      B*(min y s)^2*(|y-s|⁻¹)^3 := by
  obtain ⟨A,hA,H⟩ := Input3MovingEnvelope.stencil
  obtain ⟨B,hB,K⟩ := Input3MovingMass.exp_squares
  obtain ⟨D,hD,P⟩ := Input3MovingFirstDiff.first_squares
  refine ⟨2*B*(6*A)^2+32*D,by positivity,?_⟩
  intro i j u y s hy hy4 hs hs4 hn k l
  let d := |y-s|
  let m := min y s
  let f := fun n => coeff i y s n k l
  let a := fun n => (v j n+(2:ℂ)*shiftC j u)*(diff u)^[2] f n
  let b := fun n => diff u f n
  have hd : 0<d := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hm : 0<m := lt_min hy hs
  have hd4 : d≤4 := abs_le.mpr ⟨by linarith,by linarith⟩
  have ha (n) : ‖a n‖≤(6*A*m)*Real.exp (-(lam n*d)/16) := by
    have hw := weight_pos n
    have hw1 : 1≤weight n := by unfold weight; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hv : ‖v j n‖≤2*weight n := by simpa [v,norm_mul,Complex.norm_real,Real.norm_eq_abs] using Input3MovingMass.xi_bound n j
    have hc : ‖v j n+(2:ℂ)*shiftC j u‖≤6*weight n := by
      apply (norm_add_le _ _).trans
      rw [norm_mul]; norm_num only [Complex.norm_ofNat]
      linarith only [hv,cnorm j u,hw1]
    have h2 : ‖(diff u)^[2] f n‖≤A*m*(weight n)⁻¹*Real.exp (-(lam n*d)/16) :=
      (entry_le (((diff u)^[2] (coeff i y s)) n) k l).trans (H i u y s hy hy4.le hs hs4.le n)
    rw [show ‖a n‖=‖v j n+(2:ℂ)*shiftC j u‖*‖(diff u)^[2] f n‖ by exact norm_mul _ _]
    apply (mul_le_mul hc h2 (norm_nonneg _) (by positivity)).trans_eq
    field_simp; ring
  have ha' := K d (6*A*m) hd hd4 (by positivity) (fun n => ‖a n‖) (fun n => ⟨norm_nonneg _,ha n⟩)
  have hbs := Input3MovingFirstDiff.summable_sq (Input3DiscreteInterpolation.diff_abs (summable_coeff i hy hy4 hs hs4 hn k l) u)
  have hb := P i u y s hy hy4 hs hs4 hn k l
  have hdom (n : Lattice) : ‖(diff u)^[2] (fun n => v j n*f n) n‖^2≤2*‖a n‖^2+32*‖b n‖^2 := by
    have he := difference_linear u (v j) f (shiftC j u) (v_add j u) 1 n
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Function.iterate_one] at he
    rw [he]
    have hh : ‖(2:ℂ)*shiftC j u*diff u f n‖≤4*‖b n‖ := by
      rw [norm_mul,norm_mul]; norm_num only [Complex.norm_ofNat]
      nlinarith only [mul_le_mul_of_nonneg_right (cnorm j u) (norm_nonneg (b n))]
    have h := (norm_add_le _ _).trans (add_le_add_left hh ‖a n‖)
    apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    nlinarith only [sq_nonneg (‖a n‖-4*‖b n‖)]
  have hs' := (ha'.1.mul_left 2).add (hbs.mul_left 32)
  have hi := Summable.of_nonneg_of_le (fun n => sq_nonneg _) hdom hs'
  apply (hi.tsum_le_tsum hdom hs').trans
  rw [(ha'.1.mul_left 2).tsum_add (hbs.mul_left 32),tsum_mul_left,tsum_mul_left]
  change (∑' n, ‖b n‖^2)≤D*m^2*(d⁻¹)^3 at hb
  have HH := ha'.2
  change (∑' n, ‖a n‖^2)≤B*(6*A*m)^2*(d⁻¹)^3 at HH
  change 2*(∑' n, ‖a n‖^2)+32*(∑' n, ‖b n‖^2)≤(2*B*(6*A)^2+32*D)*m^2*(d⁻¹)^3
  nlinarith only [HH,hb]

end Input3MovingGradientSquares
