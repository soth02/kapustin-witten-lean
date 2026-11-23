import KWBoxResponseBound
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section
open Set KWCoordinateLaplacian KWMinimumTarget KWDataExist212 KWRLap453
open scoped NNReal
namespace KWBoxLinear

noncomputable def pot (n : ℕ) : Field n :=
  ⟨fun x => V x,continuousOn_iff_continuous_restrict.mp (potential_smooth.continuousOn.mono (in_half n))⟩

noncomputable def adjusted {n : ℕ} (h : ℝ) (f u : Field n) := f - h • (pot n * u)

theorem adjusted_dist {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (f u v : Field n) :
    dist (adjusted h f u) (adjusted h f v) ≤ h*‖pot n‖*dist u v := by
  apply (ContinuousMap.dist_le (mul_nonneg (mul_nonneg hh (norm_nonneg _)) dist_nonneg)).mpr
  intro x
  rw [Real.dist_eq]
  change |(f x-h*(V x*u x))-(f x-h*(V x*v x))| ≤ _
  rw [show (f x-h*(V x*u x))-(f x-h*(V x*v x)) = -(h*V x*(u x-v x)) by ring,abs_neg,abs_mul,abs_mul,abs_of_nonneg hh]
  have hv : |V x| ≤ ‖pot n‖ := (pot n).norm_coe_le_norm x
  have huv : |u x-v x| ≤ dist u v := by
    simpa only [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist (f := u) (g := v) x)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hv hh) huv (abs_nonneg _) (mul_nonneg hh (norm_nonneg _))

theorem adjusted_reg {n : ℕ} (h : ℝ) {f u : Field n} (hf : Reg 1 f) (hu : Reg 1 u) :
    Reg 1 (adjusted h f u) := by
  apply (hf.sub (contDiffOn_const.mul
    (((potential_smooth.mono (interior_subset.trans (in_half n))).of_le (by norm_num)).mul hu))).congr
  intro p hp
  simp only [lift_mem _ (interior_subset hp)]
  rfl

/-- Continue a linear solver by a bounded increment of the nonnegative potential. -/
theorem advance {n : ℕ} {t h B : ℝ} (R : Response n t) (hb : 0 < B)
    (hbound : ∀ f g : Field n, dist (R.solve f) (R.solve g) ≤ B*dist f g)
    (hh : 0 ≤ h) (hsmall : B*(h*‖pot n‖) ≤ 1/2) : Nonempty (Response n (t+h)) := by
  let T (f u : Field n) := R.solve (adjusted h f u)
  have contract (f : Field n) : ContractingWith (1/2 : ℝ≥0) (T f) := by
    refine ⟨by exact (NNReal.coe_lt_coe).mp (by norm_num),LipschitzWith.of_dist_le_mul (fun u v => ?_)⟩
    calc
      _ ≤ B*dist (adjusted h f u) (adjusted h f v) := hbound _ _
      _ ≤ B*(h*‖pot n‖*dist u v) := mul_le_mul_of_nonneg_left (adjusted_dist hh _ _ _) hb.le
      _ ≤ _ := by
        rw [← mul_assoc]
        norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
        exact mul_le_mul_of_nonneg_right hsmall dist_nonneg
  let P (f : Field n) := (contract f).fixedPoint (T f)
  have fixed (f : Field n) : R.solve (adjusted h f (P f)) = P f := (contract f).fixedPoint_isFixedPt
  have cont : Continuous P := by
    apply (LipschitzWith.of_dist_le_mul (K := ⟨2*B,by positivity⟩) (f := P) ?_).continuous
    intro f g
    have he := (contract f).fixedPoint_lipschitz_in_map (contract g) (C := B*dist f g) (by
      intro z
      exact (hbound _ _).trans_eq (by simp [adjusted,dist_eq_norm]))
    change dist (P f) (P g) ≤ _ at he
    norm_num at he
    change dist (P f) (P g) ≤ 2*B*dist f g
    linarith
  have hr (f : Field n) : Reg 1 (P f) := fixed f ▸ R.gain _
  refine ⟨⟨P,cont,hr,?_,?_⟩⟩
  · intro f hf
    obtain ⟨h2,he⟩ := R.classical _ (adjusted_reg h hf (hr f))
    rw [fixed f] at h2 he
    refine ⟨h2,?_⟩
    intro p hp
    have hx := interior_subset hp
    have e := he p hp
    rw [lift_mem (adjusted h f (P f)) hx] at e
    rw [lift_mem f hx,lift_mem (P f) hx] at *
    change t*V p*P f ⟨p,hx⟩-classicalLap _ p = f ⟨p,hx⟩-h*(V p*P f ⟨p,hx⟩) at e
    linarith
  · intro f p hp
    simpa only [fixed f] using R.boundary (adjusted h f (P f)) p hp

/-- Finitely many uniform continuation steps take the ordinary Poisson response to -Δ+V. -/
theorem install_potential {n : ℕ} (zero : Response n 0) : Nonempty (Solver n) := by
  obtain ⟨B,hB,hest⟩ := uniform_bound n
  obtain ⟨N,hN⟩ := exists_nat_gt (2*B*‖pot n‖)
  have hNpos : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  let h : ℝ := 1/N
  have hh : 0 < h := one_div_pos.mpr hNpos
  have hsmall : B*(h*‖pot n‖) ≤ 1/2 := by
    dsimp [h]
    calc
      B*(1/(N:ℝ)*‖pot n‖) = B*‖pot n‖/(N:ℝ) := by ring
      _ ≤ _ := (div_le_iff₀ hNpos).mpr (by linarith)
  have steps (j : ℕ) : Nonempty (Response n ((j : ℝ)*h)) := by
    induction j with
    | zero => simpa using (show Nonempty (Response n 0) from ⟨zero⟩)
    | succ j ih =>
      obtain ⟨R⟩ := ih
      have inc := advance R hB (hest _ (by positivity) R) hh.le hsmall
      simpa only [Nat.cast_succ,add_mul,one_mul] using inc
  have done := steps N
  have endpt : (N : ℝ)*h=1 := by dsimp [h]; field_simp
  rw [endpt] at done
  obtain ⟨R⟩ := done
  exact ⟨⟨R.solve,R.stable,R.gain,fun f hf => by simpa only [one_mul] using R.classical f hf,R.boundary⟩⟩

end KWBoxLinear
