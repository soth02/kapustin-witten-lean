import Input3SlopeCompletion
import Input3MovingOperators

open KWTargetPerturbation Input3PhysicalKernel Input3NearSlope Input3N2 Input3Shell
open MeasureTheory Set CubeOrthogonality1160
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3MovingNormal

noncomputable def tang (j : Fin 3) (p q : Point) : Op := freqOp 0 j p q + freqOp 4 j p q
noncomputable def valueD (p q : Point) : Op := (p 3)⁻¹ • physical 4 p q
noncomputable def normalD (p q : Point) : Op := opA.comp (valueD p q) -
  ((opJ 0).comp (tang 0 p q)+(opJ 1).comp (tang 1 p q)+(opJ 2).comp (tang 2 p q))
noncomputable def heightD (i : Fin 5) (p q : Point) : Op :=
  ![valueD p q,tang 0 p q,tang 1 p q,tang 2 p q,normalD p q] i
noncomputable def mag (j : Fin 3) (p q : Point) := ‖freqOp 0 j p q‖+‖freqOp 4 j p q‖
noncomputable def major (p q : Point) := (p 3)⁻¹*‖physical 4 p q‖ +
  (mag 0 p q+mag 1 p q+mag 2 p q)
noncomputable def residualNorm := 1+‖opA‖+‖opJ 0‖+‖opJ 1‖+‖opJ 2‖

theorem height_derivative (i : Fin 5) {p q : Point} (hp : p∈KWMW272.Slab)
    (hq : q∈KWMW272.Slab) (hne : p 3≠q 3) :
    HasDerivAt (fun t : ℝ => physical i (p+Pi.single 3 t) q) (heightD i p q) 0 := by
  have hg : Guard p q := ⟨hp,hq,(guard_iff _ _).2 (Or.inr hne)⟩
  fin_cases i
  · exact coordinate_derivative _ _ hg 3
  · exact physical_mixed 0 hp hq hne
  · exact physical_mixed 1 hp hq hne
  · exact physical_mixed 2 hp hq hne
  · exact physical_normal_normal hp hq hne

theorem major_bound (i : Fin 5) {p q : Point} (hy : 0<p 3) :
    ‖heightD i p q‖ ≤ residualNorm*major p q := by
  let M := major p q
  have hv : ‖valueD p q‖ ≤ (p 3)⁻¹*‖physical 4 p q‖ := by
    simpa only [valueD,Real.norm_eq_abs,abs_inv,abs_of_pos hy] using
      norm_smul_le ((p 3)⁻¹) (physical 4 p q)
  have ht (j : Fin 3) : ‖tang j p q‖ ≤ mag j p q := norm_add_le .. 
  have hn (j : Fin 3) : 0≤mag j p q := by dsimp [mag];positivity
  have hh : 0≤(p 3)⁻¹*‖physical 4 p q‖ := by positivity
  have V : ‖valueD p q‖≤M := by dsimp [M,major];linarith [hn 0,hn 1,hn 2]
  have T (j : Fin 3) : ‖tang j p q‖≤M := by
    apply (ht j).trans
    dsimp only [M,major]
    fin_cases j
    · change mag 0 p q ≤ _;linarith [hn 1,hn 2]
    · change mag 1 p q ≤ _;linarith [hn 0,hn 2]
    · change mag 2 p q ≤ _;linarith [hn 0,hn 1]
  have P : 0≤M := (norm_nonneg _).trans V
  have Mle : M≤residualNorm*M := by
    apply le_mul_of_one_le_left P
    dsimp [residualNorm];linarith [norm_nonneg opA,norm_nonneg (opJ 0),norm_nonneg (opJ 1),norm_nonneg (opJ 2)]
  have N : ‖normalD p q‖≤residualNorm*M := by
    have A := (opA.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left V (norm_nonneg _))
    have J (j : Fin 3) := ((opJ j).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (T j) (norm_nonneg _))
    apply (norm_sub_le ..).trans
    apply (add_le_add A ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
      (add_le_add (J 0) (J 1))) (J 2)))).trans
    dsimp only [residualNorm];linarith
  fin_cases i
  · exact V.trans Mle
  · exact (T 0).trans Mle
  · exact (T 1).trans Mle
  · exact (T 2).trans Mle
  · exact N

theorem continuous_major {p : Point} (hp : p∈KWMW272.Slab) {s : ℝ}
    (hs : 0<s) (hs4 : s<4) (hn : p 3≠s) :
    Continuous (fun r => major p (pt r s)) := by
  have m (j : Fin 3) : Continuous (fun r => mag j p (pt r s)) :=
    (Input3MovingOperators.slice_freq_cont 0 j hp hs hs4 hn).norm.add
      (Input3MovingOperators.slice_freq_cont 4 j hp hs hs4 hn).norm
  exact (continuous_const.mul (Input3MovingOperators.slice_physical_cont 4 hp hs hs4 hn).norm).add
    (((m 0).add (m 1)).add (m 2))

end Input3MovingNormal
