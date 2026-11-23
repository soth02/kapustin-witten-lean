import Input2AngularMultiplierContinuity
open Set MeasureTheory Filter KWSzaHtail258 Input2PolarTensorCore946
open scoped Topology ENNReal
set_option autoImplicit false
noncomputable section
namespace Input2AngularGraph

theorem multiplier_family (T : Op) (I : Set ℝ) (C ε : ℝ) (hε : 0≤ε)
    (hN : ∀ v : T.closure.domain, ∃ hm : MemLp (weighted (v:K)) 2 σ,
      ‖hm.toLp (weighted (v:K))‖≤C*(‖T.closure v‖+‖(v:K)‖))
    (A : ℝ→Sphere3→FibreOp)
    (hb : ∀ R∈I,∀ n : Sphere3, 0<(n:Euc3) 2 → (n:Euc3) 2*‖A R n‖≤ε)
    (ha : ∀ R∈I,∀ z : K, AEStronglyMeasurable (fun n => A R n (z n)) σ)
    (hC : ∀ R∈I,∀ n : Sphere3, 0<(n:Euc3) 2 → ∀ (c : ℂ) (z : CValue), A R n (c • z)=c • A R n z)
    (hc : ∀ n : Sphere3, 0<(n:Euc3) 2 → ∀ z : CValue, ContinuousOn (fun R => A R n z) I) :
    ∃ M : ℝ→T.closure.domain→ₗ[ℂ]K,
      (∀ R∈I,∀ v:T.closure.domain, (M R v:Sphere3→CValue)=ᵐ[σ] fun n => A R n ((v:K) n)) ∧
      (∀ R∈I,∀ v:T.closure.domain, ‖M R v‖≤(ε*C)*(‖T.closure v‖+‖(v:K)‖)) ∧
      ∀ v:T.closure.domain, ContinuousOn (fun R=>M R v) I := by
  classical
  have H (s:I) := multiplier_at T C ε hε hN (A s) (hb s s.2) (ha s s.2) (hC s s.2)
  choose F hr he using H
  let M : ℝ→T.closure.domain→ₗ[ℂ]K := fun R => if hR:R∈I then F ⟨R,hR⟩ else 0
  have hrep (R : ℝ) (hR : R∈I) (v:T.closure.domain) :
      (M R v:Sphere3→CValue)=ᵐ[σ] fun n => A R n ((v:K) n) := by simpa only [M,dif_pos hR] using hr ⟨R,hR⟩ v
  refine ⟨M,hrep,fun R hR v => ?_,fun v=>?_⟩
  · simpa only [M,dif_pos hR] using he ⟨R,hR⟩ v
  · obtain ⟨hm,_⟩ := hN v
    exact multiplier_continuous hε I A (v:K) hm hb (fun R hR=>ha R hR v)
      (fun n hn=>hc n hn ((v:K) n)) _ (fun R hR=>hrep R hR v)

end Input2AngularGraph
