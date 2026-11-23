import A3WeakProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
namespace KWA3LocalWeakLimit
open KWTargetPerturbation KWTargetEnergy KWRegularityImports
open KWA3CoreIBP KWA3WeakProduct KWA3LocalSmoothTests KWA3JetWeakTesting
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

/-- Strong local L2 convergence of actual scalar functions, with actual
integrability and Lp representatives exposed at each compact interior set. -/
def LocalL2Limit (f : ℕ → Point → ℝ) (g : Point → ℝ) : Prop :=
  ∀ K : Set Point, IsCompact K → K ⊆ halfSpace →
    ∃ hg : MemLp g 2 (halfSpaceMeasure.restrict K),
    ∃ hf : ∀ n, MemLp (f n) 2 (halfSpaceMeasure.restrict K),
      Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g))

theorem localL2Limit_congr {f f' : ℕ → Point → ℝ} {g g' : Point → ℝ}
    (h : LocalL2Limit f g)
    (hf : ∀ n, f n =ᵐ[halfSpaceMeasure] f' n)
    (hg : g =ᵐ[halfSpaceMeasure] g') : LocalL2Limit f' g' := by
  intro K hK hKH
  obtain ⟨hm,hn,ht⟩ := h K hK hKH
  have hgK := ae_restrict_of_ae (s := K) hg
  have hfK (n : ℕ) := ae_restrict_of_ae (s := K) (hf n)
  let hm' : MemLp g' 2 (halfSpaceMeasure.restrict K) := (memLp_congr_ae hgK).mp hm
  let hn' (n : ℕ) : MemLp (f' n) 2 (halfSpaceMeasure.restrict K) :=
    (memLp_congr_ae (hfK n)).mp (hn n)
  refine ⟨hm',hn',?_⟩
  have he (n : ℕ) : (hn n).toLp (f n) = (hn' n).toLp (f' n) :=
    (hn n).toLp_congr (hn' n) (hfK n)
  have he' : hm.toLp g = hm'.toLp g' := hm.toLp_congr hm' hgK
  simpa only [he,he'] using ht

theorem local_test_pairing (f : ℕ → Point → ℝ) (g t : Point → ℝ)
    (ht : scalarTest t) (hlim : LocalL2Limit f g) :
    Integrable (fun p => g p*t p) halfSpaceMeasure ∧
      Tendsto (fun n => ∫ p, f n p*t p ∂halfSpaceMeasure) atTop
        (𝓝 (∫ p, g p*t p ∂halfSpaceMeasure)) := by
  obtain ⟨hg,hf,hl⟩ := hlim (tsupport t) ht.2.1 ht.2.2
  let μ := halfSpaceMeasure.restrict (tsupport t)
  have htm : MemLp t 2 μ := (scalarTest_memLp t ht).mono_measure Measure.restrict_le_self
  let T : Lp ℝ 2 μ := htm.toLp t
  have he (a : Point → ℝ) (ha : MemLp a 2 μ) :
      (innerSL ℝ T) (ha.toLp a) = ∫ p, a p*t p ∂halfSpaceMeasure := by
    rw [innerSL_apply,L2.inner_def]
    calc
      _ = ∫ p, a p*t p ∂μ := by
        apply integral_congr_ae
        filter_upwards [htm.coeFn_toLp,ha.coeFn_toLp] with p hp hpa
        change (htm.toLp t) p = t p at hp
        change inner ((htm.toLp t) p) ((ha.toLp a) p) = _
        rw [hp,hpa]
        simp [real_inner_comm]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun p hp => by rw [image_eq_zero_of_nmem_tsupport hp,mul_zero])
  have hi : Integrable (fun p => g p*t p) μ := by
    apply (L2.integrable_inner (𝕜 := ℝ) T (hg.toLp g)).congr
    filter_upwards [htm.coeFn_toLp,hg.coeFn_toLp] with p hp hpg
    change inner ((htm.toLp t) p) ((hg.toLp g) p) = _
    rw [hp,hpg]
    simp [real_inner_comm]
  refine ⟨(integrableOn_iff_integrable_of_support_subset ?_).mp hi,?_⟩
  · intro p hp
    by_contra hn
    exact hp (by change g p*t p=0; rw [image_eq_zero_of_nmem_tsupport hn,mul_zero])
  · have h := (innerSL ℝ T).continuous.continuousAt.tendsto.comp hl
    simpa only [Function.comp_def,he] using h

/-- Local L2 convergence passes both compact test integrals. No a.e.-only
limit is substituted for this step. The identities for approximants are
supplied separately and will be the actual physical core IBP identities. -/
theorem weak_identity_of_local_limits (u : ℕ → Point → ℝ) (v : Point → ℝ)
    (du : ℕ → Point → ℝ) (dv : Point → ℝ) (i : Fin 4)
    (hu : LocalL2Limit u v) (hd : LocalL2Limit du dv)
    (hibp : ∀ n f, scalarTest f →
      (∫ p, u n p*D f i p ∂halfSpaceMeasure) = -(∫ p, du n p*f p ∂halfSpaceMeasure)) :
    ∀ f, scalarTest f →
      Integrable (fun p => v p*D f i p) halfSpaceMeasure ∧
      Integrable (fun p => dv p*f p) halfSpaceMeasure ∧
      (∫ p, v p*D f i p ∂halfSpaceMeasure) = -(∫ p, dv p*f p ∂halfSpaceMeasure) := by
  intro f hf
  have hdf : scalarTest (D f i) := scalarTest_derivative f hf i
  obtain ⟨hvi,hvt⟩ := local_test_pairing u v (D f i) hdf hu
  obtain ⟨hdi,hdt⟩ := local_test_pairing du dv f hf hd
  refine ⟨hvi,hdi,tendsto_nhds_unique hvt ?_⟩
  apply hdt.neg.congr'
  exact Eventually.of_forall (fun n => (hibp n f hf).symm)

/-- All physical field coordinates share the same actual local-limit argument.
The caller must supply the core identities and genuine local L2 convergence. -/
theorem correction_weak_of_local_limits (u : ℕ → Correction) (v : Correction)
    (dv : Point → Fin 4 → Slot → ℝ)
    (hv : ∀ a, LocalL2Limit (fun n p => coefficient (u n) p a) (fun p => coefficient v p a))
    (hd : ∀ i a, LocalL2Limit (fun n p => D (fun q => coefficient (u n) q a) i p)
      (fun p => dv p i a))
    (hibp : ∀ n f, scalarTest f → ∀ i a,
      (∫ p, coefficient (u n) p a*D f i p ∂halfSpaceMeasure) =
        -(∫ p, D (fun q => coefficient (u n) q a) i p*f p ∂halfSpaceMeasure)) :
    HasWeakDerivatives v dv := by
  intro f hf i a
  exact weak_identity_of_local_limits _ _ _ _ i (hv a) (hd i a)
    (fun n t ht => hibp n t ht i a) f hf

end KWA3LocalWeakLimit
