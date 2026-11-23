import Input3RemoteRowJets
import Input3ComparableLattice
open GmOffDiagSym159 GmOffDiagOverlap159 GmAffineEntrySumNorm1301 GmActualSegment224 Input3SeparatedKernel Input3ComparableSymbol
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

theorem centers_at_zero (i : Fin 5) (y s : ℝ) :
    rowCenter i (blockCenter 1 y s (decide (s≤y)))+rowCenter i (blockCenter 2 y s (decide (s≤y)))=coeff i y s 0 := by
  by_cases h : s≤y <;> fin_cases i <;>
    simp [rowCenter,blockCenter,coeff,h,mult,kPlus_zero,kMinus_zero,xi,GmZeroMode212.Hn_zero,Matrix.mul_add] <;> abel

theorem symbol_six : ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 →
    ∀ (ξ : Fin 3→ℝ) (j : Fin 3) (t : ℝ), let r:=radius (shift ξ j t)
    1≤r → ∀ p q : Fin 24,
    let f := fun u => (symbol i y s (shift ξ j u)-coeff i y s 0) p q
    ContDiffAt ℝ 6 f t ∧ ∀ m : ℕ, m≤6 → ‖iteratedDeriv m f t‖ ≤ C*(y*r)*r⁻¹^m := by
  obtain ⟨C,hC,H⟩ := rows_six
  refine ⟨2*C,by positivity,?_⟩
  intro i y s hy hy4 hs hs4 ξ j t r hr p q f
  let β := decide (s≤y)
  have ho : if β then s≤y else y≤s := by by_cases h : s≤y <;> simp [β,h,le_of_not_ge]
  let R := fun (a : ℕ) (u : ℝ) => rowCurve a y s β ξ j i u-rowCenter i (blockCenter a y s β)
  have hj (a : ℕ) (ha : a=1 ∨ a=2) : RowJet r (C*(y*r)) (fun u => R a (t+u)) := by
    have h := H a ha y s β hy hy4 hs hs4 ho (shift ξ j t) j hr i
    simpa only [R,row_translate a y s β ξ j i t] using h
  have he : (fun u => R 1 u+R 2 u)=fun u => symbol i y s (shift ξ j u)-coeff i y s 0 := by
    funext u;dsimp only [R,symbol,rowCurve]
    rw [←centers_at_zero i y s];dsimp only [β];abel
  have hh := (hj 1 (Or.inl rfl)).add (hj 2 (Or.inr rfl))
  have eq (u : ℝ) : (R 1 (t+u)+R 2 (t+u)) p q=f (t+u) := congrArg (fun M : M24 => M p q) (congrFun he (t+u))
  refine ⟨smooth_unshift _ t (by simpa only [eq] using hh.1 p q),?_⟩
  intro m hm
  have h := (entry_le _ p q).trans (hh.2 m hm)
  change ‖iteratedDeriv m (fun u => (R 1 (t+u)+R 2 (t+u)) p q) 0‖≤_ at h
  simp only [eq,iteratedDeriv_comp_const_add,Function.comp_apply,add_zero] at h
  exact h.trans_eq (by ring)

theorem lattice_six : ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 →
    ∀ (n : Lattice) (j : Fin 3) (t : ℝ), let r:=radius (Input3ComparableLattice.freq n j t)
    1≤r → ∀ p q : Fin 24, let f:=fun u => (Input3ComparableLattice.curve i y s n j u-coeff i y s 0) p q
    ContDiffAt ℝ 6 f t ∧ ∀ m : ℕ, m≤6 → ‖iteratedDeriv m f t‖ ≤ C*(y*r)*r⁻¹^m := by
  obtain ⟨A,hA,H⟩ := symbol_six
  let h := Real.pi/3
  have hh : 1≤h := by dsimp [h];linarith [Real.pi_gt_three]
  have hh0 := lt_of_lt_of_le zero_lt_one hh
  refine ⟨h^6*A,by positivity,?_⟩
  intro i y s hy hy4 hs hs4 n j t r hr p q f
  let g := fun v => (symbol i y s (shift (xi n) j v)-coeff i y s 0) p q
  have hd := H i y s hy hy4 hs hs4 (xi n) j (h*t) hr p q
  change ContDiffAt ℝ 6 g (h*t) ∧ _ at hd
  change ContDiffAt ℝ 6 (fun u => g (h*u)) t ∧ ∀ m : ℕ, m≤6 → ‖iteratedDeriv m (fun u => g (h*u)) t‖≤_
  refine ⟨hd.1.comp t (contDiffAt_const.mul contDiffAt_id),?_⟩
  intro m hm
  rw [Input3AxisScaling.local_scale g h m hm t hd.1,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hh0.le m)]
  exact (mul_le_mul (pow_le_pow_right₀ hh hm) (hd.2 m hm) (norm_nonneg _) (pow_nonneg hh0.le 6)).trans_eq (by change h^6*(A*(y*r)*r⁻¹^m)=_;ring)

end Input3RemoteFloor
