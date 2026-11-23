import SharedConnectionJetExpansion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

/-! Multiplying by the integrable height scale leaves a finite polynomial.
No bound on the actual singular fields is a premise of the algebraic identity. -/
noncomputable section
set_option maxRecDepth 4000
namespace KWScaledSourcePolynomial
open KWStaticKWAlgebra KWTargetFermiResidual KWSharedConnectionJetExpansion
open scoped ContDiff

-- Register existing checked smoothness rules for this finite polynomial proof.
attribute [fun_prop] ContDiff
attribute [local fun_prop] contDiff_id contDiff_const ContDiff.comp contDiff_fst
  contDiff_snd contDiff_apply ContDiff.add ContDiff.sub ContDiff.neg ContDiff.mul
  ContDiff.smul ContDiff.sum ContDiff.prodMk

def linearTwo (C : Structure) (B a b : Fields) (i j : Fin 4) : Vec :=
  bracket (B i) (a j)+bracket (a i) (B j)-(∑k : Fin 4,C i j k • a k)+
    hodge (fun u v=>bracket (B u) (b v)-bracket (B v) (b u)-
      (∑k : Fin 4,C u v k • b k)) i j

def quadraticTwo (a b : Fields) (i j : Fin 4) : Vec :=
  bracket (a i) (a j)-bracket (b i) (b j)+
    hodge (fun u v=>bracket (a u) (b v)-bracket (a v) (b u)) i j

def poleTwo (T a b : Fields) (i j : Fin 4) : Vec :=
  -bracket (T i) (b j)-bracket (b i) (T j)+
    hodge (fun u v=>bracket (a u) (T v)-bracket (a v) (T u)) i j

def polynomialRow (y q : ℝ) (C : Structure) (B T a b : Fields) (db : Jets)
    (i j : Fin 4) : Vec :=
  y • linearTwo C B a b i j+q • quadraticTwo a b i j+poleTwo T a b i j+
    hodge (fun u v=>db u v-db v u) i j

def polynomialDivergence (y q : ℝ) (div : Fin 4 → ℝ) (B T a b : Fields) (db : Jets) : Vec :=
  -(∑i : Fin 4, (db i i+y • (bracket (B i) (b i)+div i • b i)+
    bracket (a i) (T i)+q • bracket (a i) (b i)))

def polynomial (y q : ℝ) (C : Structure) (div : Fin 4 → ℝ)
    (B T a b : Fields) (db : Jets) : Fin 7 → Vec :=
  ![polynomialRow y q C B T a b db 0 1,polynomialRow y q C B T a b db 0 2,
    polynomialRow y q C B T a b db 0 3,polynomialRow y q C B T a b db 1 2,
    polynomialRow y q C B T a b db 1 3,polynomialRow y q C B T a b db 2 3,
    polynomialDivergence y q div B T a b db]

private theorem bracket_scale_left (r : ℝ) (a b : Vec) :
    bracket (r • a) b=r • bracket a b := by
  ext k
  fin_cases k <;> simp [bracket] <;> ring

private theorem bracket_scale_right (r : ℝ) (a b : Vec) :
    bracket a (r • b)=r • bracket a b := by
  ext k
  fin_cases k <;> simp [bracket] <;> ring

set_option maxHeartbeats 0 in
/-- For tau=y^(2-beta), y/tau=y^(beta-1) and y²/tau=y^beta.
Thus all displayed polynomial weights stay bounded at y=0 when1<beta<2. -/
theorem rescaled_increment (tau y : ℝ) (ht : tau≠0) (hy : y≠0)
    (C : Structure) (div : Fin 4 → ℝ) (B T a b : Fields) (db : Jets) :
    tau • sourceIncrement C div B (y⁻¹ • T) ((y/tau) • a) ((y/tau) • b) (tau⁻¹ • db)=
      polynomial y (y^2/tau) C div B T a b db := by
  ext row k
  fin_cases row <;>
    simp [sourceIncrement,rowIncrement,connectionIncrement,higgsIncrement,exteriorIncrement,
      divergenceIncrement,polynomial,polynomialRow,polynomialDivergence,
      linearTwo,quadraticTwo,poleTwo,hodge,bracket_scale_left,bracket_scale_right,
      Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  all_goals
    field_simp [ht,hy]
    ring

abbrev Input := ℝ × ℝ × Structure × (Fin 4 → ℝ) × Fields × Fields × Fields × Fields × Jets

def evaluate (x : Input) : Fin 7 → Vec :=
  polynomial x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
    x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2

set_option maxHeartbeats 0 in
private theorem evaluate_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) evaluate := by
  apply contDiff_pi.mpr
  intro row
  apply contDiff_pi.mpr
  intro k
  fin_cases row <;> fin_cases k <;>
    simp [evaluate,polynomial,polynomialRow,polynomialDivergence,
      linearTwo,quadraticTwo,poleTwo,hodge,bracket,Finset.sum_apply,
      Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail,
      Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
  all_goals fun_prop

/-- A uniform Lipschitz constant for the explicit finite polynomial on every
bounded set of normalized inputs. Actual input bounds remain a separate task. -/
theorem polynomial_lipschitz (M : ℝ) : ∃C : ℝ, 0≤C ∧
    ∀x x' : Input, ‖x‖≤M → ‖x'‖≤M → ‖evaluate x-evaluate x'‖≤C*‖x-x'‖ := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Input) M).exists_bound_of_continuousOn
    (evaluate_smooth.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro x x' hx hx'
  have hmem (z : Input) (hz : ‖z‖≤M) : z∈Metric.closedBall (0:Input) M := by
    simpa [Metric.mem_closedBall,dist_zero_right] using hz
  exact (convex_closedBall (0:Input) M).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => evaluate_smooth.differentiable (by norm_num) z)
    (fun z hz => (hB z hz).trans (le_max_left _ _)) (hmem x' hx') (hmem x hx)

end KWScaledSourcePolynomial
