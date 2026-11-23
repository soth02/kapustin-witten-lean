import Input2AngularGraphTests

open Set MeasureTheory Filter KWSzaHtail258 Input2PolarTensorCore946
open scoped ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace Input2AngularGraph

abbrev FibreOp := CValue→L[ℝ]CValue

theorem fibre_bound {ε : ℝ} (hε : 0≤ε) (A : Sphere3→FibreOp)
    (hb : ∀ n : Sphere3, 0<(n:Euc3) 2 → (n:Euc3) 2*‖A n‖≤ε) (v : K) :
    ∀ᵐ n ∂σ, ‖A n (v n)‖≤‖ε • weighted v n‖ := by
  filter_upwards [ae_restrict_mem (isOpen_lt continuous_const
    ((EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).continuous.comp continuous_subtype_val)).measurableSet] with n hn
  have hn' : 0<(n:Euc3) 2 := hn
  have hr : ‖A n‖≤ε*((n:Euc3) 2)⁻¹ := by
    rw [←div_eq_mul_inv,le_div_iff₀ hn'];simpa only [mul_comm] using hb n hn'
  apply ((A n).le_opNorm (v n)).trans
  have hh := mul_le_mul_of_nonneg_right hr (norm_nonneg (v n))
  simpa only [weighted,norm_smul,Real.norm_eq_abs,abs_of_nonneg hε,abs_of_nonneg (inv_nonneg.mpr hn'.le),mul_assoc] using hh

private theorem fibre_linear (T : Op) (A : Sphere3→FibreOp)
    (hm : ∀ v : T.closure.domain, MemLp (fun n => A n ((v:K) n)) 2 σ)
    (hC : ∀ n : Sphere3, 0<(n:Euc3) 2 → ∀ (c : ℂ) (z : CValue), A n (c • z)=c • A n z) :
    ∃ M : T.closure.domain→ₗ[ℂ]K, ∀ v : T.closure.domain, (M v:Sphere3→CValue)=ᵐ[σ] fun n => A n ((v:K) n) := by
  let F := fun v : T.closure.domain => (hm v).toLp (fun n => A n ((v:K) n))
  have rep (v : T.closure.domain) : (F v:Sphere3→CValue)=ᵐ[σ] (fun n => A n ((v:K) n)) := (hm v).coeFn_toLp
  have hpos : ∀ᵐ (n:Sphere3) ∂σ, 0<(n:Euc3) 2 := ae_restrict_mem (isOpen_lt continuous_const
    ((EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).continuous.comp continuous_subtype_val)).measurableSet
  let M : T.closure.domain→ₗ[ℂ]K := {
    toFun := F
    map_add' := by
      intro v w;apply Lp.ext
      filter_upwards [rep (v+w),rep v,rep w,Lp.coeFn_add (v:K) (w:K),Lp.coeFn_add (F v) (F w)] with n h hv hw hvw hr
      rw [h,hr,Pi.add_apply,hv,hw];change A n (((v:K)+(w:K)) n)=_
      rw [hvw,Pi.add_apply,map_add]
    map_smul' := by
      intro a v;apply Lp.ext
      filter_upwards [hpos,rep (a • v),rep v,Lp.coeFn_smul a (v:K),Lp.coeFn_smul a (F v)] with n hn h hv h1 h2
      change F (a • v) n=(a • F v) n
      rw [h,h2,Pi.smul_apply,hv];change A n ((a • (v:K)) n)=_
      rw [h1,Pi.smul_apply,hC n hn]
  }
  exact ⟨M,rep⟩

private theorem norm_of_rep {a v : K} (A : Sphere3→FibreOp) {ε : ℝ} (hε : 0≤ε)
    (hb : ∀ n : Sphere3, 0<(n:Euc3) 2 → (n:Euc3) 2*‖A n‖≤ε)
    (ha : (a:Sphere3→CValue)=ᵐ[σ] fun n => A n (v n)) (g : MemLp (weighted v) 2 σ) :
    ‖a‖≤ε*‖g.toLp (weighted v)‖ := by
  let b : K := g.toLp (weighted v)
  have hr : (b:Sphere3→CValue)=ᵐ[σ] weighted v := g.coeFn_toLp
  have hh : ∀ᵐ n ∂σ, ‖a n‖≤‖(ε • b:K) n‖ := by
    filter_upwards [ha,fibre_bound hε A hb v,Lp.coeFn_smul ε b,hr] with n h h1 h2 h3
    rwa [h,h2,Pi.smul_apply,h3]
  have estimate : ‖a‖≤‖ε • b‖ := Lp.norm_le_norm_of_ae_le hh
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε] using estimate

private theorem member_of_bound {v : K} {A : Sphere3→FibreOp} {ε : ℝ} (hε : 0≤ε)
    (hb : ∀ n : Sphere3, 0<(n:Euc3) 2 → (n:Euc3) 2*‖A n‖≤ε)
    (ha : AEStronglyMeasurable (fun n => A n (v n)) σ) (h : MemLp (weighted v) 2 σ) :
    MemLp (fun n => A n (v n)) 2 σ :=
  (h.const_smul ε).mono ha (fibre_bound hε A hb v)

theorem multiplier_at (T : Op) (C ε : ℝ) (hε : 0≤ε)
    (hN : ∀ v : T.closure.domain, ∃ hm : MemLp (weighted (v:K)) 2 σ,
      ‖hm.toLp (weighted (v:K))‖≤C*(‖T.closure v‖+‖(v:K)‖))
    (A : Sphere3→FibreOp)
    (hb : ∀ n : Sphere3, 0<(n:Euc3) 2 → (n:Euc3) 2*‖A n‖≤ε)
    (ha : ∀ z : K, AEStronglyMeasurable (fun n => A n (z n)) σ)
    (hC : ∀ n : Sphere3, 0<(n:Euc3) 2 → ∀ (c : ℂ) (z : CValue), A n (c • z)=c • A n z) :
    ∃ M : T.closure.domain→ₗ[ℂ]K,
      (∀ v : T.closure.domain, (M v:Sphere3→CValue)=ᵐ[σ] fun n => A n ((v:K) n)) ∧
      ∀ v : T.closure.domain, ‖M v‖≤(ε*C)*(‖T.closure v‖+‖(v:K)‖) := by
  have hm (v : T.closure.domain) : MemLp (fun n => A n ((v:K) n)) 2 σ := by
    obtain ⟨h,_⟩ := hN v
    exact member_of_bound hε hb (ha (v:K)) h
  obtain ⟨M,rep⟩ := fibre_linear T A hm hC
  refine ⟨M,rep,?_⟩
  intro v
  obtain ⟨g,hg⟩ := hN v
  have h := norm_of_rep A hε hb (rep v) g
  simpa only [mul_assoc] using h.trans (mul_le_mul_of_nonneg_left hg hε)

end Input2AngularGraph
