import GmAffineEntrySumNorm1301
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open scoped BigOperators
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmFiniteMatrixLift202

lemma inclusion_jet (m : ℕ) (g : ℝ → ℝ) (x : ℝ)
    (hg : ContDiffAt ℝ 6 g x) (hm : m ≤ 6) :
    iteratedDeriv m (fun t => Complex.ofReal (g t)) x =
      Complex.ofReal (iteratedDeriv m g x) := by
  have h := Complex.ofRealCLM.iteratedFDeriv_comp_left hg (i := m)
    (by exact_mod_cast hm)
  simpa only [iteratedDeriv_eq_iteratedFDeriv, Function.comp_def,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Complex.ofRealCLM_apply] using
    congrArg (fun F => F (fun _ : Fin m => (1 : ℝ))) h

lemma sum_jet {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, ContDiffAt ℝ 6 (f i) 0) (m : ℕ) (hm : m ≤ 6) :
    iteratedDeriv m (fun t => ∑ i ∈ s, f i t) 0 =
      ∑ i ∈ s, iteratedDeriv m (f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : iteratedDeriv m (fun _ : ℝ => (0 : ℂ)) = fun _ => 0 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [iteratedDeriv_succ, ih (by omega)]; simp
    exact congrFun hz 0
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, ContDiffAt ℝ 6 (f j) 0 :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [show (fun t => f i t + ∑ j ∈ s, f j t) =
      f i + (fun t => ∑ j ∈ s, f j t) from rfl,
      iteratedDeriv_add (hfi.of_le (by exact_mod_cast hm))
        ((ContDiffAt.sum hfs).of_le (by exact_mod_cast hm)), ih hfs]

lemma norm_sum {ι : Type*} (s : Finset ι)
    (A : ι → GmAffineEntrySumNorm1301.Mat) :
    GmAffineEntrySumNorm1301.N (∑ i ∈ s, A i) ≤
      ∑ i ∈ s, GmAffineEntrySumNorm1301.N (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [GmAffineEntrySumNorm1301.N]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (GmAffineEntrySumNorm1301.N_add _ _).trans (add_le_add_left ih _)

theorem finite_matrix_sixjet202
    (n : ℕ) (g : Fin n → ℝ → ℝ)
    (A : Fin n → Matrix (Fin 24) (Fin 24) ℂ)
    (hg : ∀ i, ContDiffAt ℝ 6 (g i) 0) :
    (∀ p q : Fin 24, ContDiffAt ℝ 6
      (fun t : ℝ => (∑ i : Fin n, (Complex.ofReal (g i t)) • A i) p q) 0) ∧
    ∀ m : ℕ, m ≤ 6 →
      (GmAffineEntrySumNorm1301.J m
        (fun t : ℝ => ∑ i : Fin n, (Complex.ofReal (g i t)) • A i) =
          (∑ i : Fin n, (Complex.ofReal (iteratedDeriv m (g i) (0 : ℝ))) • A i)) ∧
      GmAffineEntrySumNorm1301.N
        (GmAffineEntrySumNorm1301.J m
          (fun t : ℝ => ∑ i : Fin n, (Complex.ofReal (g i t)) • A i)) ≤
        ∑ i : Fin n, |iteratedDeriv m (g i) 0| *
          GmAffineEntrySumNorm1301.N (A i) := by
  have hc (i : Fin n) : ContDiffAt ℝ 6 (fun t => Complex.ofReal (g i t)) 0 :=
    (hg i).continuousLinearMap_comp Complex.ofRealCLM
  have he (p q : Fin 24) : ∀ i : Fin n,
      ContDiffAt ℝ 6 (fun t => Complex.ofReal (g i t) * A i p q) 0 :=
    fun i => (hc i).mul contDiffAt_const
  constructor
  · intro p q
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      ContDiffAt.sum (s := Finset.univ) (fun i _ => he p q i)
  · intro m hm
    have hj : GmAffineEntrySumNorm1301.J m
        (fun t : ℝ => ∑ i : Fin n, Complex.ofReal (g i t) • A i) =
        ∑ i : Fin n, Complex.ofReal (iteratedDeriv m (g i) (0 : ℝ)) • A i := by
      ext p q
      simp only [GmAffineEntrySumNorm1301.J, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [sum_jet Finset.univ _ (fun i _ => he p q i) m hm]
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [mul_comm (Complex.ofReal (g i _)) (A i p q)]
      rw [GmAffineScalar192.const_mul_jet]
      change A i p q * iteratedDeriv m (fun t => Complex.ofReal (g i t)) 0 = _
      rw [inclusion_jet m (g i) 0 (hg i) hm]
      exact mul_comm _ _
    refine ⟨hj, ?_⟩
    rw [hj]
    calc
      _ ≤ ∑ i : Fin n, GmAffineEntrySumNorm1301.N
          (Complex.ofReal (iteratedDeriv m (g i) 0) • A i) := norm_sum _ _
      _ = _ := by simp only [GmAffineEntrySumNorm1301.N_smul, Complex.norm_real,
        Real.norm_eq_abs]
end GmFiniteMatrixLift202
