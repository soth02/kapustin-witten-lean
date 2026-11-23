import Diagonal526
set_option autoImplicit false
noncomputable section
namespace KWExtract526
open Filter Set KWCoordinateLaplacian KWMinimumTarget KWLimit513 KWExtract520
open scoped Topology ContDiff

theorem diagonal_cauchy (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v) (m : ℕ) :
    UniformCauchySeqOn (fun k => KWExtract516.jetTriple (v (diagonal v hb k))) atTop (compactSet m) := by
  intro U hU
  have hc := chain_cauchy v hb m U hU
  rw [prod_atTop_atTop_eq] at hc ⊢
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  refine eventually_atTop.mpr ⟨(max m (max N.1 N.2), max m (max N.1 N.2)), ?_⟩
  intro p hp x hx
  have hm1 : m ≤ p.1 := (le_max_left _ _).trans hp.1
  have hm2 : m ≤ p.2 := (le_max_left _ _).trans hp.2
  obtain ⟨l, hl, he⟩ := chain_tail v hb (m+1) (p.1+1) (Nat.add_le_add_right hm1 1) p.1
  obtain ⟨r, hr, hf⟩ := chain_tail v hb (m+1) (p.2+1) (Nat.add_le_add_right hm2 1) p.2
  have hNl : N.1 ≤ l := (le_max_left N.1 N.2).trans ((le_max_right m _).trans (hp.1.trans hl))
  have hNr : N.2 ≤ r := (le_max_right N.1 N.2).trans ((le_max_right m _).trans (hp.2.trans hr))
  simpa only [diagonal, he, hf] using hN (l,r) ⟨hNl,hNr⟩ x hx

theorem global_cauchy (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v)
    (K : Set Point) (hK : IsCompact K) (hKH : K ⊆ scalarHalfSpace) :
    UniformCauchySeqOn (fun k => KWExtract516.jetTriple (v (diagonal v hb k))) atTop K := by
  obtain ⟨m, hm⟩ := compactSet_cofinal K hK hKH
  exact (diagonal_cauchy v hb m).mono hm

theorem c2Extraction : KWLimit513.C2Extraction := by
  intro v hb
  have hphi := diagonal_strictMono v hb
  have hC := global_cauchy v hb
  have he1 : ∀ w : Point → ℝ, decode1 ∘ KWExtract516.jetTriple w = fderiv ℝ w :=
    fun w => funext (decode1_jet w)
  have he2 : ∀ w : Point → ℝ, decode2 ∘ KWExtract516.jetTriple w = fderiv ℝ (fderiv ℝ w) :=
    fun w => funext (decode2_jet w)
  have hC0 : ∀ K : Set Point, IsCompact K → K ⊆ scalarHalfSpace → UniformCauchySeqOn (fun k => v (diagonal v hb k)) atTop K := by
    intro K hK hKH
    simpa only [Function.comp_apply, decode0_jet] using decode0_uniform.comp_uniformCauchySeqOn (hC K hK hKH)
  have hC1 : ∀ K : Set Point, IsCompact K → K ⊆ scalarHalfSpace → UniformCauchySeqOn (fun k => fderiv ℝ (v (diagonal v hb k))) atTop K := by
    intro K hK hKH
    simpa only [he1] using decode1_uniform.comp_uniformCauchySeqOn (hC K hK hKH)
  have hC2 : ∀ K : Set Point, IsCompact K → K ⊆ scalarHalfSpace → UniformCauchySeqOn (fun k => fderiv ℝ (fderiv ℝ (v (diagonal v hb k)))) atTop K := by
    intro K hK hKH
    simpa only [he2] using decode2_uniform.comp_uniformCauchySeqOn (hC K hK hKH)
  obtain ⟨u, h0⟩ := limit_of_compact_cauchy (fun k => v (diagonal v hb k)) hC0
  obtain ⟨d, h1⟩ := limit_of_compact_cauchy (fun k => fderiv ℝ (v (diagonal v hb k))) hC1
  obtain ⟨dd, h2⟩ := limit_of_compact_cauchy (fun k => fderiv ℝ (fderiv ℝ (v (diagonal v hb k)))) hC2
  exact ⟨diagonal v hb, u, c2Limit_of_raw v hb _ u d dd hphi h0 h1 h2
    (second_limit_continuous v hb _ hphi dd h2)⟩
end KWExtract526
