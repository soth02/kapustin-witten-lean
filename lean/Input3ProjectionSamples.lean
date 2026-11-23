import MWLitFiniteRangeApplication914
import Input3PhysicalIdentification

open MWLitSpModeContract784 KWTargetPerturbation MeasureTheory Set
open Input3PhysicalKernel (pt pt_height)
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3FiniteChart

abbrev Space := Fin 3 → ℝ
def angle (n : Fin 3 → ℤ) (x : Space) := ∑ j : Fin 3, xi n j * x j

theorem interior_quarter (n : Fin 3 → ℤ) (hn : n ≠ 0) :
    ∃ x : Space, x ∈ CubeOrthogonality1160.Q 3 ∧ angle n x = Real.pi/2 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.1 hn
  have hab : (1 : ℝ) ≤ |(n j : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
  have hz : (n j : ℝ) ≠ 0 := by exact_mod_cast hj
  let t := 3/(2*(n j:ℝ))
  have ht : |t| < 3 := by
    dsimp [t]
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by norm_num : (0:ℝ)<2),
      div_lt_iff₀ (by linarith)]
    linarith
  refine ⟨Pi.single j t, fun k => ?_, ?_⟩
  · by_cases hk : k=j
    · subst k; simpa using abs_lt.1 ht
    · simp [Pi.single_eq_of_ne hk]
  · unfold angle
    rw [Finset.sum_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl,mul_zero])
       (fun h => absurd (Finset.mem_univ j) h)]
    rw [Pi.single_eq_same,xi]
    dsimp [t]; field_simp; ring

theorem kernel_samples {n : Fin 3 → ℤ} (hn : n ≠ 0) {t : Space} (ht : angle n t = Real.pi/2) (x z : Space) :
    modeKernel n (x-z) = Real.cos (angle n x) * modeKernel n (0-z) +
      Real.sin (angle n x) * modeKernel n (t-z) := by
  have h (v : Space) : angle n (v-z) = angle n v - angle n z := by
    simp only [angle,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  change (if _ then 1 else 2*Real.cos (angle n (x-z))) = _ 
  simp only [modeKernel,if_neg hn]
  change 2*Real.cos (angle n (x-z)) = Real.cos (angle n x)*(2*Real.cos (angle n (0-z))) +
    Real.sin (angle n x)*(2*Real.cos (angle n (t-z)))
  rw [h,h,h,ht,show angle n 0 = 0 by simp [angle],zero_sub,Real.cos_neg,
    Real.cos_sub (angle n x),Real.cos_sub (Real.pi/2),Real.cos_pi_div_two,Real.sin_pi_div_two]
  ring

theorem chart_pt {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 4) {x : Space} (hx : x ∈ CubeOrthogonality1160.Q 3) :
    pt x y ∈ KWMW268.Q0box 0 := by
  refine ⟨fun j => ?_,?_⟩
  · simpa [KWMW268.a,pt,Fin.snoc_castSucc] using hx j
  · simpa only [pt_height] using hy

theorem chart_zero {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 4) : pt 0 y ∈ KWMW268.Q0box 0 :=
  chart_pt hy (fun j => by norm_num)

noncomputable def sampleProfile (U : Point → KWFmu370.St) (t : Space) (y : ℝ) : ModeState :=
  ![KWXprimeU0.flat (U (pt 0 y)), KWXprimeU0.flat (U (pt t y))]

theorem projection_two_samples (u : KWXprimeU1.Xprime) {n : Fin 3 → ℤ} (hn : n ≠ 0)
    {t : Space} (htc : t ∈ CubeOrthogonality1160.Q 3) (ht : angle n t = Real.pi/2)
    (p : Point) (hp : p ∈ KWMW268.Q0box 0) :
    let P := modeProjFun n (KWHmu396.Tq 0 0 u.val)
    P p = Real.cos (phase n p) • P (pt 0 (p 3)) + Real.sin (phase n p) • P (pt t (p 3)) := by
  let x : Space := fun j => p j.castSucc
  let F := fun z : Space => KWHmu396.Tq 0 0 u.val (cellPoint z (p 3))
  let K := fun (r z : Space) => modeKernel n (r-z) • F z
  let μ : Measure Space := volume.restrict (univ.pi (fun _ : Fin 3 => Ioo (-3:ℝ) 3))
  have hy : p 3 ∈ Ioo (0:ℝ) 4 := hp.2
  have hi (r : Space) (hr : r ∈ CubeOrthogonality1160.Q 3) : Integrable (K r) μ := by
    have hh := MWLitFiniteRangeApplication914.kernel_slice_integrable n u (chart_pt hy hr)
    simpa only [K,F,pt,Fin.snoc_castSucc,Fin.snoc_last] using hh
  let a := Real.cos (phase n p)
  let b := Real.sin (phase n p)
  have he (z : Space) : K x z = a • K 0 z + b • K t z := by
    dsimp only [K,a,b]
    rw [kernel_samples hn ht x z,add_smul,smul_smul,smul_smul]
    rfl
  have hI : (∫ z, K x z ∂μ) = a • (∫ z, K 0 z ∂μ) + b • (∫ z, K t z ∂μ) := by
    simp_rw [he]
    have h0 : Integrable (fun z => a • K 0 z) μ := (hi 0 (fun _ => by norm_num)).smul a
    have h1 : Integrable (fun z => b • K t z) μ := (hi t htc).smul b
    rw [integral_add h0 h1,integral_smul,integral_smul]
  change (1/216:ℝ) • (∫ z, K x z ∂μ) = _
  rw [hI,smul_add]
  simp only [modeProjFun,pt,Fin.snoc_castSucc,Fin.snoc_last]
  change _ = a • ((1/216:ℝ) • ∫ z, K 0 z ∂μ) + b • ((1/216:ℝ) • ∫ z, K t z ∂μ)
  module

theorem projected_profile (PiX : (Fin 3 → ℤ) → KWXprimeU1.Xprime →ₗ[ℝ] KWXprimeU1.Xprime)
    (hI2 : ∀ n u, EqOn (KWHmu396.Tq 0 0 (PiX n u).val) (modeProjFun n (KWHmu396.Tq 0 0 u.val)) (KWMW268.Q0box 0))
    {n : Fin 3 → ℤ} (hn : n ≠ 0) {t : Space} (htc : t ∈ CubeOrthogonality1160.Q 3) (ht : angle n t = Real.pi/2)
    (u : KWXprimeU1.Xprime) :
    let U := KWHmu396.Tq 0 0 (PiX n u).val
    EqOn U (embedModeProfile n (sampleProfile U t)) (KWMW268.Q0box 0) := by
  intro U p hp
  have h := projection_two_samples u hn htc ht p hp
  change _ = _ + _ at h
  have hy : p 3 ∈ Ioo (0:ℝ) 4 := hp.2
  rw [← hI2 n u hp,← hI2 n u (chart_zero hy),← hI2 n u (chart_pt hy htc)] at h
  apply KWXprimeU0.flat.injective
  change KWXprimeU0.flat (KWHmu396.Tq 0 0 (PiX n u).val p) = _
  rw [h]
  simp [embedModeProfile,sampleProfile,U]

end Input3FiniteChart
