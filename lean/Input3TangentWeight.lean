import Input3GeneralMoments

open KWTargetPerturbation KWXprimeU1 MeasureTheory Set
open Input3FiniteChart (Space angle)
open Input3PhysicalKernel (pt pt_height pt_slab)
open Input3OriginalProjectors
open KWFmu370 (St)
open MWLitSpModeContract784 (xi phase modeKernel)
set_option autoImplicit false
noncomputable section
namespace Input3ModeCommutation

def SampleLaw (n : Label) (t : Space) : Prop := ∀ x z : Space,
  weight n x z = Real.cos (angle n x) * weight n 0 z + Real.sin (angle n x) * weight n t z

theorem select_samples (n : Label) : ∃ t : Space, SampleLaw n t := by
  by_cases hn : n = 0
  · subst n
    exact ⟨0,fun x z => by simp [weight,modeKernel,angle,xi]⟩
  obtain ⟨t,_,ht⟩ := Input3FiniteChart.interior_quarter n hn
  exact ⟨t,Input3FiniteChart.kernel_samples hn ht⟩

theorem sample_value {n : Label} {t : Space} (h : SampleLaw n t) (U : Point → St)
    (hc : ContinuousOn U KWMW272.Slab) (p : Point) (hs : p 3 ∈ band) :
    candidate n t U p = moment n (fun j => p j.castSucc) U (p 3) := by
  let x : Space := fun j => p j.castSucc
  let a := Real.cos (phase n p)
  let b := Real.sin (phase n p)
  let K := fun (r z : Space) => weight n r z • U (pt z (p 3))
  have he (z : Space) : K x z = a • K 0 z + b • K t z := by
    dsimp only [K,a,b]
    rw [h x z,add_smul,smul_smul,smul_smul]
    rfl
  change a • ((1/216:ℝ) • ∫ z in cell,K 0 z) + b • ((1/216:ℝ) • ∫ z in cell,K t z) =
    (1/216:ℝ) • ∫ z in cell, K x z
  simp_rw [he]
  have h0 : IntegrableOn (fun z => a • K 0 z) cell := (slice_int n 0 U hc hs).smul a
  have h1 : IntegrableOn (fun z => b • K t z) cell := (slice_int n t U hc hs).smul b
  rw [integral_add h0 h1,integral_smul,integral_smul,smul_add]
  module

def slope (n : Label) (t x : Space) (j : Fin 3) (z : Space) : ℝ :=
  (Real.sin (angle n x) * xi n j) * weight n 0 z - (Real.cos (angle n x) * xi n j) * weight n t z

theorem angle_line (n : Label) (x : Space) (j : Fin 3) (r : ℝ) :
    angle n (x - r • (Pi.single j (1:ℝ) : Space)) = angle n x - r * xi n j := by
  simp only [angle,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk,mul_zero,mul_zero])
    (fun h => absurd (Finset.mem_univ j) h),Pi.single_eq_same,mul_one,mul_comm]

theorem weight_line {n : Label} {t : Space} (h : SampleLaw n t) (x z : Space) (j : Fin 3) :
    HasDerivAt (fun r : ℝ => weight n x (z + r • (Pi.single j 1 : Space))) (slope n t x j z) 0 := by
  have he (r : ℝ) : weight n x (z + r • (Pi.single j 1 : Space)) = weight n (x - r • (Pi.single j 1 : Space)) z := by
    unfold weight
    congr 1
    abel
  have d : HasDerivAt (fun r : ℝ => angle n x - r * xi n j) (-xi n j) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (xi n j)).const_sub (angle n x))
  simp_rw [he,fun r : ℝ => h (x - r • (Pi.single j 1 : Space)) z,angle_line]
  convert (d.cos.mul_const (weight n 0 z)).add (d.sin.mul_const (weight n t z)) using 1
  simp [slope]
  ring

theorem weight_smooth (n : Label) (x : Space) : ContDiff ℝ 1 (weight n x) := by
  by_cases hn : n=0
  · subst n; simpa [weight,modeKernel] using (contDiff_const (n := 1) (c := (1:ℝ)) (𝕜 := ℝ) (E := Space))
  change ContDiff ℝ 1 (fun z : Space => if n=0 then 1 else 2*Real.cos (∑ j : Fin 3, xi n j * (x j - z j)))
  simp only [if_neg hn,Fin.sum_univ_three]
  have d (j : Fin 3) : ContDiff ℝ 1 (fun z : Space => xi n j * (x j - z j)) :=
    contDiff_const.mul (contDiff_const.sub (contDiff_apply ℝ ℝ j))
  exact contDiff_const.mul (((d 0).add (d 1)).add (d 2)).cos

theorem slice_smooth (U : Point → St) (hc : ContDiffOn ℝ 1 U KWMW272.Slab) {s : ℝ}
    (hs : s ∈ band) : ContDiff ℝ 1 (fun z : Space => U (pt z s)) := by
  have hpt : ContDiff ℝ 1 (fun z : Space => pt z s) := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [pt_height] using (contDiff_const (𝕜 := ℝ) (E := Space) (c := s) (n := 1))
    · simpa only [pt,Fin.snoc_castSucc] using (contDiff_apply ℝ ℝ j (n := 1))
  exact (contDiffOn_univ.mp (hc.comp hpt.contDiffOn (fun z _ => (pt_slab z s).2 hs)))

theorem pt_add_tangent (z : Space) (s : ℝ) (j : Fin 3) (r : ℝ) :
    pt (z + r • (Pi.single j 1 : Space)) s = pt z s + r • (Pi.single j.castSucc 1 : Point) := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · change s = s + r * (Pi.single j.castSucc (1:ℝ) : Point) 3
    rw [Pi.single_eq_of_ne (show (3:Fin 4) ≠ j.castSucc from (Fin.castSucc_ne_last j).symm),mul_zero,add_zero]
  · simp [pt,Fin.snoc_castSucc,Pi.single_apply]

theorem shifted_deriv (U : Point → St) (hc : ContDiffOn ℝ 1 U KWMW272.Slab) (z : Space) {s : ℝ}
    (hs : s ∈ band) (j : Fin 3) :
    HasDerivAt (fun r : ℝ => U (pt (z + r • (Pi.single j 1 : Space)) s))
      (fderiv ℝ U (pt z s) (Pi.single j.castSucc 1)) 0 := by
  simp_rw [pt_add_tangent]
  have hp := (pt_slab z s).2 hs
  have d := ((hc.differentiableOn le_rfl _ hp).differentiableAt (KWMW272.Slab_open.mem_nhds hp)).hasFDerivAt
  have hline := ((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single j.castSucc (1:ℝ) : Point)).const_add (pt z s)
  simp only [zero_smul,add_zero,one_smul] at hline
  have d' : HasFDerivAt U (fderiv ℝ U (pt z s)) (pt z s + (0:ℝ) • (Pi.single j.castSucc 1 : Point)) := by simpa using d
  exact d'.comp_hasDerivAt 0 hline

end Input3ModeCommutation
