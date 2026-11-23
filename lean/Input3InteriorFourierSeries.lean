import Input3InteriorPolynomialWeights
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
open Set Filter GmOffDiagSym159 Input3AllPeriod Input3SeparatedKernel KWTargetPerturbation
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3InteriorSmooth

def series (k : ℕ) (W : Weight) (w : Lattice→ℝ→Vec) (p : Point) : Vec :=
  ∑' n, W n (term k n (w n) p)

theorem weighted_terms {k : ℕ} {W : Weight} (hW : Polynomial k W) {H : Lattice→ℝ} (hH : Rapid k H)
    (w : Lattice→ℝ→Vec) (p : Point) (hh : ∀ n, ‖w n (p 3)‖≤H n) :
    Summable (fun n => W n (term k n (w n) p)) := by
  apply Summable.of_norm_bounded _ (weighted_sum hW hH)
  intro n
  exact ((W n).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((term_norm ..).le.trans (hh n)) (norm_nonneg _))

theorem differentiated {k : ℕ} {a d : ℝ} (ha : 0<a) (w : Lattice→ℝ→Vec)
    (hd : ∀ n y, y∈Ioo a d → HasDerivAt (w n) ((generator k n y).mulVec (w n y)) y)
    {H : Lattice→ℝ} (hH : Rapid k H) (hh : ∀ n y, y∈Ioo a d → ‖w n y‖≤H n)
    {W : Weight} (hW : Polynomial k W) {p : Point} (hp : p∈window a d) :
    DifferentiableAt ℝ (series k W w) p ∧ ∀ v : Point, fderiv ℝ (series k W w) p v =
      series k (fun n => (W n).comp (tangent k n v)) w p +
      (p 3)⁻¹ • series k (fun n => (W n).comp (normal v)) w p := by
  let F (n : Lattice) := fun x : Point => W n (term k n (w n) x)
  let D (n : Lattice) (x : Point) := (W n).comp (fderiv ℝ (term k n (w n)) x)
  let C := (3+symbolCost)+a⁻¹*‖matrixAction Ac‖
  have hC : 0≤C := by dsimp only [C];have := symbolCost_nonneg;positivity
  have hD (n : Lattice) {x : Point} (hx : x∈window a d) : HasFDerivAt (F n) (D n x) x :=
    (W n).hasFDerivAt.comp x (term_jet k n _ x (hd n _ hx)).1.hasFDerivAt
  have sum_bound := (weighted_sum hW (raise hH)).mul_left C
  have hb (n : Lattice) (x : Point) (hx : x∈window a d) :
      ‖D n x‖≤C*(‖W n‖*((1+radius k n)*H n)) := by
    have hjet := jet_bound ha hx.1 (hd n _ hx)
    have hR : 0≤1+radius k n := by linarith [radius_nonneg k n]
    apply ((W n).opNorm_comp_le _).trans
    apply (mul_le_mul_of_nonneg_left hjet (norm_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh n _ hx) (mul_nonneg hC hR)) (norm_nonneg _)).trans_eq
    dsimp only [C];ring
  have hF := hasFDerivAt_tsum_of_isPreconnected sum_bound (window_open a d) (window_connected a d)
    (fun n _ hx => hD n hx) hb hp (weighted_terms hW hH w p (fun n => hh n _ hp)) hp
  refine ⟨hF.differentiableAt,fun v => ?_⟩
  rw [show fderiv ℝ (series k W w) p=_ from hF.fderiv]
  have hDsum : Summable (fun n => D n p) := Summable.of_norm_bounded _ sum_bound (fun n => hb n p hp)
  rw [show (∑' n,D n p) v=∑' n,D n p v from (ContinuousLinearMap.apply ℝ Vec v).map_tsum hDsum]
  let T : Weight := fun n => (W n).comp (tangent k n v)
  let A : Weight := fun n => (W n).comp (normal v)
  have ti := weighted_terms (post_tangent hW v) hH w p (fun n => hh n _ hp)
  have ai := weighted_terms (post_fixed hW (normal v)) hH w p (fun n => hh n _ hp)
  change _=(∑' n, T n (term k n (w n) p))+(p 3)⁻¹ • ∑' n, A n (term k n (w n) p)
  rw [←ai.tsum_const_smul,←ti.tsum_add (ai.const_smul _)]
  apply tsum_congr
  intro n
  simp only [D,ContinuousLinearMap.comp_apply,(term_jet k n (w n) p (hd n _ hp)).2 v,map_add,map_smul,T,A]

/-- Repeated Cartesian differentiation closes on polynomially bounded frequency
operators. The only variable scalar coefficient in the normal derivative is 1/y. -/
theorem series_smooth {k : ℕ} {a d : ℝ} (ha : 0<a) (w : Lattice→ℝ→Vec)
    (hd : ∀ n y, y∈Ioo a d → HasDerivAt (w n) ((generator k n y).mulVec (w n y)) y)
    {H : Lattice→ℝ} (hH : Rapid k H) (hh : ∀ n y, y∈Ioo a d → ‖w n y‖≤H n)
    {W : Weight} (hW : Polynomial k W) : ContDiffOn ℝ ∞ (series k W w) (window a d) := by
  apply contDiffOn_infty.mpr
  intro m
  induction m generalizing W with
  | zero =>
    apply contDiffOn_zero.mpr;intro p hp
    exact (differentiated ha w hd hH hh hW hp).1.continuousAt.continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (window_open a d)).mpr
    refine ⟨fun p hp => (differentiated ha w hd hH hh hW hp).1.differentiableWithinAt,by simp,?_⟩
    apply contDiffOn_clm_apply.mpr
    intro v
    have hI : ContDiffOn ℝ m (fun p : Point => (p 3)⁻¹) (window a d) :=
      (contDiff_apply ℝ ℝ (3:Fin 4)).contDiffOn.inv (fun _ hx => (ha.trans hx.1).ne')
    apply ((ih (post_tangent hW v)).add (hI.smul (ih (post_fixed hW (normal v))))).congr
    intro p hp
    exact (differentiated ha w hd hH hh hW hp).2 v

end Input3InteriorSmooth
