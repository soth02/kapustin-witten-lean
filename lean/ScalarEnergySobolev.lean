import ScalarWeakSobolev
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false
namespace KWScalarWeakSobolev
open KWTargetPerturbation KWA3CoreIBP MeasureTheory Set Filter
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace

theorem l2_sq_integral {α : Type*} [MeasurableSpace α]
    (mu : Measure α) (g : α→ℝ) (hg : MemLp g 2 mu) :
    (eLpNorm g 2 mu).toReal^2=∫p,g p^2 ∂mu := by
  rw [←Lp.norm_toLp g hg,←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with p hp
  simp only [hp,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem sum_four_sq (a : Fin 4→ℝ) : (∑i,a i)^2≤4*∑i,a i^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s:=Finset.univ) (f:=a) (g:=fun _=> (1:ℝ))
  simpa only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,mul_comm] using h

def sobolevEnergyC : ℝ := 4*(sobolevC:ℝ)^2

/-- Converts the proved weak Sobolev inequality to its real energy form.
All four weak gradient components are explicit and square-integrable. -/
theorem scalar_energy_sobolev (f : Point→ℝ) (g : Fin 4→Point→ℝ)
    (hf : AEStronglyMeasurable f volume) (hg : ∀i,MemLp (g i) 2 volume)
    (hs : eLpNorm f 4 volume≤(sobolevC:ℝ≥0∞)*∑i : Fin 4,eLpNorm (g i) 2 volume) :
    MemLp f 4 volume ∧ (eLpNorm f 4 volume).toReal^2≤
      sobolevEnergyC*(∫p,∑i : Fin 4,(g i p)^2) := by
  have hr : (sobolevC:ℝ≥0∞)*(∑i : Fin 4,eLpNorm (g i) 2 volume)<⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.sum_lt_top.mpr fun i _=>(hg i).2)
  have hmem : MemLp f 4 volume := ⟨hf,hs.trans_lt hr⟩
  refine ⟨hmem,?_⟩
  have ht := ENNReal.toReal_mono hr.ne hs
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_sum
    (fun i _=>(hg i).2.ne)] at ht
  have hsq := sq_le_sq₀ ENNReal.toReal_nonneg
    (mul_nonneg sobolevC.coe_nonneg (Finset.sum_nonneg fun _ _=>ENNReal.toReal_nonneg)) |>.2 ht
  have hc := mul_le_mul_of_nonneg_left
    (sum_four_sq (fun i=>(eLpNorm (g i) 2 volume).toReal)) (sq_nonneg (sobolevC:ℝ))
  have hi : (∫p,∑i : Fin 4,(g i p)^2)=∑i : Fin 4,(eLpNorm (g i) 2 volume).toReal^2 := by
    rw [integral_finset_sum]
    · exact Finset.sum_congr rfl (fun i _=>(l2_sq_integral volume (g i) (hg i)).symm)
    · intro i _
      simpa only [pow_two] using (hg i).integrable_mul (hg i)
  rw [hi]
  unfold sobolevEnergyC
  nlinarith [hsq,hc]

end KWScalarWeakSobolev
