import Input3InteriorSymbolBounds
import Input3InteriorRapidDecay
open Set KWTargetPerturbation Input3SeparatedKernel Input3AllPeriod
set_option autoImplicit false
noncomputable section
namespace Input3InteriorSmooth

abbrev Weight := Lattice → Vec→L[ℝ]Vec

def Polynomial (k : ℕ) (W : Weight) : Prop := ∃ C : ℝ, 0≤C ∧ ∃ m : ℕ, ∀ n, ‖W n‖≤C*(1+radius k n)^m

theorem polynomial_id (k : ℕ) : Polynomial k (fun _ => ContinuousLinearMap.id ℝ Vec) :=
  ⟨1,zero_le_one,0,fun _ => by simp⟩

theorem post_tangent {k : ℕ} {W : Weight} (hW : Polynomial k W) (v : Point) :
    Polynomial k (fun n => (W n).comp (tangent k n v)) := by
  obtain ⟨C,hC,m,H⟩ := hW
  let D := (3+symbolCost)*‖v‖
  have hD : 0≤D := mul_nonneg (by linarith [symbolCost_nonneg]) (norm_nonneg _)
  refine ⟨C*D,mul_nonneg hC hD,m+1,fun n => ?_⟩
  have hP : 0≤(1+radius k n)^m := pow_nonneg (by linarith [radius_nonneg k n]) _
  exact ((W n).opNorm_comp_le _).trans ((mul_le_mul (H n) (tangent_bound k n v)
    (norm_nonneg _) (mul_nonneg hC hP)).trans_eq (by dsimp only [D];rw [pow_succ];ring))

theorem post_fixed {k : ℕ} {W : Weight} (hW : Polynomial k W) (A : Vec→L[ℝ]Vec) :
    Polynomial k (fun n => (W n).comp A) := by
  obtain ⟨C,hC,m,H⟩ := hW
  refine ⟨C*‖A‖,mul_nonneg hC (norm_nonneg _),m,fun n => ?_⟩
  exact ((W n).opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_right (H n) (norm_nonneg _)).trans_eq (by ring))

theorem weighted_sum {k : ℕ} {W : Weight} (hW : Polynomial k W) {H : Lattice→ℝ} (hH : Rapid k H) :
    Summable (fun n => ‖W n‖*H n) := by
  obtain ⟨C,_,m,h⟩ := hW
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (hH.1 n)) _ ((hH.2 m).mul_left C)
  intro n;exact (mul_le_mul_of_nonneg_right (h n) (hH.1 n)).trans_eq (mul_assoc ..)

theorem raise {k : ℕ} {H : Lattice→ℝ} (hH : Rapid k H) : Rapid k (fun n => (1+radius k n)*H n) := by
  refine ⟨fun n => mul_nonneg (by linarith [radius_nonneg k n]) (hH.1 n),fun m => ?_⟩
  simpa only [pow_succ,mul_assoc] using hH.2 (m+1)

def window (a d : ℝ) : Set Point := {p | p 3∈Ioo a d}

theorem window_open (a d : ℝ) : IsOpen (window a d) := isOpen_Ioo.preimage (continuous_apply (3:Fin 4))

theorem window_connected (a d : ℝ) : IsPreconnected (window a d) :=
  ((convex_Ioo a d).linear_preimage (ContinuousLinearMap.proj (3:Fin 4) : Point→L[ℝ]ℝ).toLinearMap).isPreconnected

theorem jet_bound {k : ℕ} {n : Lattice} {a : ℝ} (ha : 0<a) {w : ℝ→Vec} {p : Point} (hy : a<p 3)
    (h : HasDerivAt w ((generator k n (p 3)).mulVec (w (p 3))) (p 3)) :
    ‖fderiv ℝ (term k n w) p‖≤((3+symbolCost)+a⁻¹*‖matrixAction GmOffDiagSym159.Ac‖)*(1+radius k n)*‖w (p 3)‖ := by
  let G := 3+symbolCost
  let D := ‖matrixAction GmOffDiagSym159.Ac‖
  let r := 1+radius k n
  let f := term k n w p
  have hG : 0≤G := by dsimp only [G];linarith [symbolCost_nonneg]
  have hr : 1≤r := by dsimp only [r];linarith [radius_nonneg k n]
  have hD : 0≤D := norm_nonneg _
  have hia := inv_nonneg.mpr ha.le
  have hiy := inv_pos.mpr (ha.trans hy)
  have hC := mul_nonneg (mul_nonneg (add_nonneg hG (mul_nonneg hia hD)) (zero_le_one.trans hr)) (norm_nonneg (w (p 3)))
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  rw [(term_jet k n w p h).2 v]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hiy]
  have A := ((tangent k n v).le_opNorm f).trans (mul_le_mul_of_nonneg_right (tangent_bound k n v) (norm_nonneg _))
  have B := ((normal v).le_opNorm f).trans (mul_le_mul_of_nonneg_right (normal_bound v) (norm_nonneg _))
  apply (add_le_add A (mul_le_mul (inv_le_inv₀ (ha.trans hy) ha |>.mpr hy.le) B (norm_nonneg _) hia)).trans
  change G*‖v‖*r*‖f‖+a⁻¹*(D*‖v‖*‖f‖)≤(G+a⁻¹*D)*r*‖w (p 3)‖*‖v‖
  rw [show ‖f‖=‖w (p 3)‖ from term_norm ..]
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hia hD) (norm_nonneg (w (p 3)))) (norm_nonneg v)) (sub_nonneg.mpr hr)]

end Input3InteriorSmooth
