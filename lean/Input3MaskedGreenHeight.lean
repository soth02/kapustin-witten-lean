import Input3MaskedGreenSlice
open MeasureTheory Set CubeOrthogonality1160 Input3AllPeriodSeparation
open GmOffDiagSym159 Input3SeparatedKernel KWTargetPerturbation KWMW268 KWMW272 KWFmu370
open Input3ForcedFlux (forcingModes)
open Input3AllPeriod (branch)
open Input3OriginalProjectors (band)
open scoped Matrix Interval Topology
set_option autoImplicit false
noncomputable section
namespace Input3MaskedGreen

def sideValue (side : Bool) (S : Finset Label) (m : Label→ℂ) (B : Label→M24) (G : Point→St)
    (y : ℝ) (x : Space) (i : Fin 24) (s : ℝ) : ℂ :=
  ∑ n∈S, (m n*phase 3 n x)*((B n).mulVec ((branch side 0 n y s).mulVec (forcingModes 0 n G s)) i)

theorem coeff_branch {y s : ℝ} (n : Label) : coeff 0 y s n=branch (decide (s≤y)) 0 n y s := by
  rw [Input3AllPeriod.branch_zero_period]
  by_cases h : s≤y <;> simp [coeff,GmOffDiagSym159.mult,h]

def leftInner (S : Finset Label) (m : Label→ℂ) (B : Label→M24) (G : Point→St)
    (y s : ℝ) (x : Space) (i : Fin 24) := innerSymbol S m (fun n => B n * coeff 0 y s n) G s x i

theorem inner_eq_side (S : Finset Label) (m : Label→ℂ) (B : Label→M24) {G : Point→St} (hc : ContinuousOn G Slab)
    (y : ℝ) {s : ℝ} (hs : s∈band) (x : Space) (i : Fin 24) :
    leftInner S m B G y s x i = sideValue (decide (s≤y)) S m B G y x i s := by
  rw [leftInner,slice_formula S m _ hc hs]
  simp only [coeff_branch,sideValue,Matrix.mulVec_mulVec]

private theorem replace_interval {f g : ℝ→ℂ} {a b : ℝ} (hab : a≤b)
    (hf : IntervalIntegrable f volume a b) (h : EqOn f g (Ioo a b)) :
    IntervalIntegrable g volume a b ∧ (∫ t in a..b, f t)=∫ t in a..b,g t := by
  have e := intervalIntegrable_iff_integrableOn_Ioo_of_le (μ:=volume) (f:=f) hab
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    exact (e.mp hf).congr_fun h measurableSet_Ioo
  · simp only [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo h

private theorem weighted_integral {ι : Type*} (S : Finset ι) (w : ι→ℂ) (v : ι→ℝ→ℂ)
    {a b : ℝ} (h : ∀ n, IntervalIntegrable (v n) volume a b) :
    IntervalIntegrable (fun s => ∑ n∈S,w n*v n s) volume a b ∧
    (∫ s in a..b, ∑ n∈S,w n*v n s)=∑ n∈S, w n*(∫ s in a..b,v n s) := by
  let u := fun n s => w n*v n s
  have hu (n : ι) : IntervalIntegrable (u n) volume a b := (h n).const_mul _
  constructor
  · have e : (∑ n∈S, u n)=(fun s => ∑ n∈S,w n*v n s) := by funext s;simp only [Finset.sum_apply,u]
    exact e ▸ IntervalIntegrable.sum S (fun n _ => hu n)
  · rw [intervalIntegral.integral_finset_sum (f:=u) (fun n _ => hu n)]
    simp only [u,intervalIntegral.integral_const_mul]

theorem left_finite (S : Finset Label) (m : Label→ℂ) (B : Label→M24) (V G : Point→St)
    (hc : ContinuousOn G Slab) (hi : IntegrableOn G (Q0box 0))
    {y b : ℝ} (hy : 0<y) (hyb : y≤b) (hb : b<4)
    (hmode : ∀ n i, profile 0 V y n i =
      (∫ s in (0:ℝ)..y, (branch true 0 n y s).mulVec (forcingModes 0 n G s) i) +
      (∫ s in y..b, (branch false 0 n y s).mulVec (forcingModes 0 n G s) i))
    (x : Space) (i : Fin 24) :
    IntervalIntegrable (fun s => leftInner S m B G y s x i) volume 0 b ∧
    (∑ n∈S, (m n*phase 3 n x)*(B n).mulVec (profile 0 V y n) i) =
      ∫ s in (0:ℝ)..b, leftInner S m B G y s x i := by
  let g := fun side n s => (branch side 0 n y s).mulVec (forcingModes 0 n G s)
  let v := fun side n s => (B n).mulVec (g side n s) i
  let w := fun n => m n*phase 3 n x
  have hI (n : Label) := Input3ForcedFlux.matrix_modes (cR (KWXprimeU0.M 3).transpose) hc hi n
  have il0 (n : Label) (l : Fin 24) : IntervalIntegrable (fun t => g true n t l) volume 0 y :=
    Input3ForcedFlux.lower_integrable (hI n).1 (hI n).2 ⟨hy,hyb.trans_lt hb⟩ l
  have ir0 (n : Label) (l : Fin 24) : IntervalIntegrable (fun t => g false n t l) volume y b :=
    ((Input3ForcedFlux.branch_source_cont (hI n).1 false y l).mono
      (show uIcc y b ⊆ band by rw [uIcc_of_le hyb];exact fun _ h => ⟨hy.trans_le h.1,h.2.trans_lt hb⟩)).intervalIntegrable
  have mat (side : Bool) (n : Label) (a c : ℝ) (h : ∀ l, IntervalIntegrable (fun s => g side n s l) volume a c) :
      IntervalIntegrable (v side n) volume a c ∧
      (∫ s in a..c, v side n s)=(B n).mulVec (fun l => ∫ s in a..c,g side n s l) i := by
    exact weighted_integral Finset.univ (B n i) (fun l s => g side n s l) h
  have il (n : Label) := (mat true n _ _ (il0 n)).1
  have ir (n : Label) := (mat false n _ _ (ir0 n)).1
  have side_int (side : Bool) (a c : ℝ) (h : ∀ n, IntervalIntegrable (v side n) volume a c) :
      IntervalIntegrable (sideValue side S m B G y x i) volume a c ∧
      (∫ s in a..c, sideValue side S m B G y x i s)=∑ n∈S, w n*(∫ s in a..c,v side n s) := by
    exact weighted_integral S w (v side) h
  obtain ⟨aL,el⟩ := side_int true _ _ il
  obtain ⟨aR,er⟩ := side_int false _ _ ir
  have L := replace_interval hy.le aL (g:=fun s => leftInner S m B G y s x i) (fun s hs => by
    simpa only [decide_eq_true hs.2.le] using (inner_eq_side S m B hc y ⟨hs.1,(hs.2.trans_le hyb).trans hb⟩ x i).symm)
  have R := replace_interval hyb aR (g:=fun s => leftInner S m B G y s x i) (fun s hs => by
    simpa only [decide_eq_false (not_le.mpr hs.1)] using (inner_eq_side S m B hc y ⟨hy.trans hs.1,hs.2.trans hb⟩ x i).symm)
  refine ⟨L.1.trans R.1,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals L.1 R.1,←L.2,←R.2,el,er,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have hm : profile 0 V y n = (fun l => ∫ s in (0:ℝ)..y,g true n s l)+(fun l => ∫ s in y..b,g false n s l) :=
    funext (hmode n)
  rw [hm,Matrix.mulVec_add,Pi.add_apply,(mat true n _ _ (il0 n)).2,(mat false n _ _ (ir0 n)).2,mul_add]

end Input3MaskedGreen
