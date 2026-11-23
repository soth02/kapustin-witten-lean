import Input3MovingGradientSquares
import Input3MovingSlice
import Input3SlopeFreqOperator
open MeasureTheory GmOffDiagOverlap159 Input3SeparatedKernel CubeOrthogonality1160
open Input3LocalFourierL2 Input3NearSlope Input3UniformModes Input3GradientSynthesis
set_option autoImplicit false
noncomputable section
namespace Input3MovingEntries

theorem values : ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → y<4 → 0<s → s<4 →
    y≠s → ∀ k l : Fin 24,
    (∫ r in Q 3, (‖r‖+|y-s|)^(1/3:ℝ)*‖kernel i y s r k l‖)≤C*(min y s)*|y-s|^(-(2/3):ℝ) ∧
    (∫ r in Q 3, ‖kernel i y s r k l‖)≤C*(min y s/|y-s|) := by
  obtain ⟨U,hU,HR⟩ := Input3MovingMass.raw_squares
  obtain ⟨V,hV,HS⟩ := Input3MovingFirstDiff.second_squares
  obtain ⟨C,hC,H⟩ := Input3MovingSlice.synthesis hU hV
  refine ⟨C,hC,?_⟩
  intro i y s hy hy4 hs hs4 hn k l
  let f := fun n => coeff i y s n k l
  have h := H |y-s| (min y s) (abs_pos.mpr (sub_ne_zero.mpr hn)) (lt_min hy hs) f
    (summable_coeff i hy hy4 hs hs4 hn k l) (HR i y s hy hy4.le hs hs4.le hn k l)
    (fun j => HS i j y s hy hy4.le hs hs4.le hn k l)
  simpa only [f,entry_synth i hy hy4 hs hs4 hn k l] using h

theorem freq_synth (i : Fin 5) (j : Fin 3) (y s : ℝ) (k l : Fin 24) (r : Tangent) :
    F216 (fun n => v j n*coeff i y s n k l) r=freqEntry i j y s r k l := by
  simp [F216,freqEntry,xiFactor,v,tsum_mul_left]

theorem freq_summable (i : Fin 5) (j : Fin 3) {y s : ℝ} (hy : 0<y) (hy4 : y<4) (hs : 0<s) (hs4 : s<4)
    (hn : y≠s) (k l : Fin 24) : Summable fun n => ‖v j n*coeff i y s n k l‖ := by
  obtain ⟨_,_,H⟩ := weighted_mass
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (H i j y s hy hy4 hs hs4 hn).1
  intro n
  rw [norm_mul]
  exact mul_le_mul (xi_norm j n).le (entry_le _ k l) (norm_nonneg _) (abs_nonneg _)

theorem freq_cont (i : Fin 5) (j : Fin 3) {y s : ℝ} (hy : 0<y) (hy4 : y<4) (hs : 0<s) (hs4 : s<4)
    (hn : y≠s) (k l : Fin 24) : Continuous (fun r => freqEntry i j y s r k l) :=
  (synth_cont _ (freq_summable i j hy hy4 hs hs4 hn k l)).congr (freq_synth i j y s k l)

theorem gradients : ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ), 0<y → y<4 → 0<s → s<4 →
    y≠s → ∀ k l : Fin 24,
    (∫ r in Q 3, (‖r‖+|y-s|)^(1/3:ℝ)*‖freqEntry i j y s r k l‖)≤C*(min y s/|y-s|)*|y-s|^(-(2/3):ℝ) ∧
    (∫ r in Q 3, ‖freqEntry i j y s r k l‖)≤C*((min y s/|y-s|)/|y-s|) := by
  obtain ⟨U,hU,HR⟩ := Input3MovingGradientSquares.raw
  obtain ⟨V,hV,HS⟩ := Input3MovingGradientSquares.diff2
  obtain ⟨C,hC,H⟩ := Input3MovingSlice.synthesis hU hV
  refine ⟨C,hC,?_⟩
  intro i j y s hy hy4 hs hs4 hn k l
  let d := |y-s|
  let m := min y s
  let f := fun n => v j n*coeff i y s n k l
  have hd : 0<d := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hm : 0<m := lt_min hy hs
  have R := HR i j y s hy hy4.le hs hs4.le hn k l
  have S := HS i j
  have h := H d (m/d) hd (div_pos hm hd) f (freq_summable i j hy hy4 hs hs4 hn k l)
    (R.trans_eq (by change U*m^2*(d⁻¹)^7=U*(m/d)^2*(d⁻¹)^5; ring))
    (fun u => (S u y s hy hy4 hs hs4 hn k l).trans_eq (by change V*m^2*(d⁻¹)^3=V*(m/d)^2*d⁻¹; ring))
  simpa only [f,freq_synth] using h

end Input3MovingEntries
