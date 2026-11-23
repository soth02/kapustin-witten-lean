import Local449
import Controls449
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace KWSeam449
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHmu396 KWHmu401 KWFmu370

theorem chart_and_slab (k : ℕ) (mu : ℝ) (u : ℕ → MState k)
    (hu : ∀ n, u n ∈ HmuS k mu)
    (hc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      hmuNorm k (1/3) mu (u m - u n) < e) :
    (∃ F : Point → St,
      TendstoUniformlyOn (fun n => PhiF k mu (classSeq k mu u hu n)) F atTop (Q0box k) ∧
      DifferentiableOn ℝ F (Q0box k) ∧
      ∀ i : Fin 4, TendstoUniformlyOn (fun n => PhiD k mu i (classSeq k mu u hu n))
        (fun p => rS (p 3) • fderiv ℝ F p (Pi.single i 1)) atTop (Q0box k)) ∧
    (∃ G' : Point → (Point →L[ℝ] St),
      TendstoLocallyUniformlyOn (fun n p => fderiv ℝ (lift k (u n)) p) G' atTop Slab) := by
  have hq := classSeq_cauchy k mu u hu hc
  exact ⟨chart_limit_full _ hq,
    KWSeam435S.slab_clause1 k mu u hu (offseam_of_cauchy k mu u hu hq)⟩

theorem C1_joint (k : ℕ) (mu : ℝ) :
    (∀ n, KWSeam449C.family k mu n ∈ HmuS k mu) ∧
    KWSeam449C.family k mu 0 ≠ KWSeam449C.family k mu 1 ∧
    CauchySeq (classSeq k mu (KWSeam449C.family k mu) (KWSeam449C.family_mem k mu)) ∧
    KWSeam435S.OffSeamChartCauchy k (KWSeam449C.family k mu) ∧
    (∃ G' : Point → (Point →L[ℝ] St),
      TendstoLocallyUniformlyOn (fun n p => fderiv ℝ (lift k (KWSeam449C.family k mu n)) p)
        G' atTop Slab) := by
  have hc := KWSeam449C.family_class_cauchy k mu
  have ho := offseam_of_cauchy k mu _ (KWSeam449C.family_mem k mu) hc
  exact ⟨KWSeam449C.family_mem k mu, KWSeam449C.family_nonconstant k mu, hc, ho,
    KWSeam435S.slab_clause1 k mu _ (KWSeam449C.family_mem k mu) ho⟩
end KWSeam449
