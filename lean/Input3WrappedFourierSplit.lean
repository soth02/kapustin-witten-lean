import Input3LocalCubeEnergy
import Input3NearActionSuppliers

open scoped BigOperators
open Input3SeparatedKernel Input3PhysicalKernel Input3Shell KWTargetPerturbation GmOffDiagOverlap159
set_option autoImplicit false
noncomputable section
namespace Input3WrappedFourier

theorem phase_wrapped (j : Fin 3) (r : Fin 3 → ℝ) : (2/3:ℝ)*|wrap (r j)| ≤ ‖dj j r‖ := by
  let x := r j
  let k := toIocDiv (by norm_num : (0:ℝ)<6) (-3) x
  have he : wrap x + k • (6:ℝ) = x := toIocMod_add_toIocDiv_zsmul ..
  have h : |wrap x| ≤ 3 := by
    have z := toIocMod_mem_Ioc (by norm_num : (0:ℝ)<6) (-3) x
    exact abs_le.mpr ⟨z.1.le,by change toIocMod _ (-3) x ≤ 3; linarith [z.2]⟩
  let v : Fin 3 → ℝ := fun _ => wrap x
  have hh := Input3LocalFourierL2.phase_lower j v h
  have e : dj j r = dj j v := by
    unfold dj
    change Complex.exp (-((Real.pi/3*x:ℝ):ℂ)*Complex.I)-1 = Complex.exp (-((Real.pi/3*wrap x:ℝ):ℂ)*Complex.I)-1
    have e1 : -((Real.pi/3*x:ℝ):ℂ)*Complex.I = -((Real.pi/3*wrap x:ℝ):ℂ)*Complex.I+
      ((-k:ℤ):ℂ)*(2*Real.pi*Complex.I) := by
      conv_lhs => rw [← he]
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [e]; exact hh

/-- Away from the vertical sector at least one circular Fourier-difference
denominator bounds the full four-dimensional wrapped radius. -/
theorem horizontal_phase {p q : Point} (hr : 0 < rT p q) (hd : 2*|p 3-q 3| ≤ rT p q) :
    ∃ j : Fin 3, rT p q / 6 ≤ ‖dj j (disp p q)‖ := by
  let r := rT p q
  let w := fun j : Fin 3 => wrap (disp p q j)
  have hcoords : ∃ j : Fin 3, r/4 ≤ |w j| := by
    by_contra! hall
    have bounds (j : Fin 3) : |w j|^2 ≤ (r/4)^2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hall j).le 2
    have hy : |p 3-q 3|^2 ≤ (r/2)^2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hd]) 2
    have heq : r^2 = ∑ j : Fin 3, |w j|^2 + (p 3-q 3)^2 :=
      Real.sq_sqrt (add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))
    rw [Fin.sum_univ_three] at heq
    rw [sq_abs] at hy
    nlinarith only [bounds 0,bounds 1,bounds 2,hy,heq,sq_pos_of_pos hr]
  obtain ⟨j,h⟩ := hcoords
  refine ⟨j,le_trans ?_ (phase_wrapped j (disp p q))⟩
  change r/6 ≤ 2/3*|w j|; linarith

theorem synth_bound (r : Fin 3 → ℝ) (f : Lattice → ℂ) (hf : Summable (fun n => ‖f n‖)) :
    ‖F216 f r‖ ≤ ∑' n, ‖f n‖ := by
  have h (n : Lattice) : ‖ephase r n • f n‖ = ‖f n‖ := by rw [norm_smul,phase_norm,one_mul]
  have hs := hf.congr (fun n => (h n).symm)
  have ht := norm_tsum_le_tsum_norm hs
  simp only [h] at ht
  unfold F216
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ht

/-- Low mass is paid directly and high mass after six exact summation-by-parts steps. -/
theorem split_bound (j : Fin 3) (r : Fin 3 → ℝ) (low high : Lattice → ℂ)
    (hl : Summable (fun n => ‖low n‖)) (hh : Summable (fun n => ‖high n‖))
    (hd : Summable (fun n => ‖(diff j)^[6] high n‖)) {h : ℝ} (h0 : 0 < h)
    (hphase : h ≤ ‖dj j r‖) :
    ‖F216 (low+high) r‖ ≤ (∑' n, ‖low n‖)+h⁻¹^6*(∑' n, ‖(diff j)^[6] high n‖) := by
  have phas (f : Lattice → ℂ) (hf : Summable (fun n => ‖f n‖)) :
      Summable fun n => ephase r n • f n := Summable.of_norm_bounded _ hf
        (fun n => by rw [norm_smul,phase_norm,one_mul])
  have eq : F216 (low+high) r = F216 low r+F216 high r := by
    unfold F216
    simp only [Pi.add_apply,smul_add,(phas _ hl).tsum_add (phas _ hh)]
  have ht := (iter_step159 j r 6 high (phas _ hh)).2
  have hhi := synth_bound r ((diff j)^[6] high) hd
  rw [ht,norm_smul,norm_pow] at hhi
  have hle := pow_le_pow_left₀ h0.le hphase 6
  have h2 := (mul_le_mul_of_nonneg_right hle (norm_nonneg (F216 high r))).trans hhi
  have h3 : ‖F216 high r‖ ≤ h⁻¹^6*(∑' n, ‖(diff j)^[6] high n‖) := by
    rw [inv_pow]
    exact (le_inv_mul_iff₀ (pow_pos h0 6)).mpr h2
  rw [eq]
  exact (norm_add_le ..).trans (add_le_add (synth_bound r low hl) h3)

end Input3WrappedFourier
