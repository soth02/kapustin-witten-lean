/-
Packet 089, LANE A.  Uniform convergence of the SAMPLED jets on the whole unit
sphere, and a uniform sup bound for the original sampled jets.

Everything is transported from the accepted 088 compact `C^1` convergence on the
compact sampled sphere `C089 r`.  The chain-rule factor `r` of `angularDeriv` is
carried explicitly (`normSample089`); no Pi isometry is assumed anywhere — the
Pi-to-Hilbert passage is the explicit finite comparison `norm_le_of_slots089`.
-/
import EnergyData089

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWJetsA089

open MeasureTheory Measure Metric Set
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWAngularCarrier
open KWActual070 KWDeriv075 KWInteger084 KWEnergy085 KWEnergyData089
open KWValueCarrier KWAngularOperator KWSingular035 KWScalarIBP
open KWCSliceJets KWStaticKWAlgebra KWRegularityImports KWAngularCoreUnique
open KWScalarIBP032
open KWCompact088 KWCompactFinal088
open scoped RealInnerProductSpace ENNReal ContDiff

/-! ## 0.  Finite comparison lemmas (no isometry is assumed) -/

/-- One coordinate of a Euclidean vector is dominated by its Hilbert norm. -/
theorem abs_coord_le089 {ι : Type} [Fintype ι] (y : EuclideanSpace ℝ ι) (i : ι) :
    |y i| ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ‖y i‖ ^ 2 ≤ ∑ k : ι, ‖y k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖y k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs] at h2

/-- **The explicit Pi-to-Hilbert comparison.**  `Slot` has 24 elements and
`√24 ≤ 5`, so a uniform slot bound `δ` gives the Hilbert bound `5δ`. -/
theorem norm_le_of_slots089 {x : ValueVec} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ s : Slot, |x s| ≤ δ) : ‖x‖ ≤ 5 * δ := by
  rw [EuclideanSpace.norm_eq]
  have hcard : (Finset.univ : Finset Slot).card = 24 := by decide
  have hsum : ∑ s : Slot, ‖x s‖ ^ 2 ≤ (5 * δ) ^ 2 := by
    have hstep : ∀ s : Slot, ‖x s‖ ^ 2 ≤ δ ^ 2 := by
      intro s
      have h1 := h s
      have h2 : ‖x s‖ = |x s| := Real.norm_eq_abs _
      nlinarith [abs_nonneg (x s)]
    calc ∑ s : Slot, ‖x s‖ ^ 2 ≤ ∑ _s : Slot, δ ^ 2 :=
          Finset.sum_le_sum (fun s _ => hstep s)
      _ = 24 * δ ^ 2 := by rw [Finset.sum_const, hcard]; ring
      _ ≤ (5 * δ) ^ 2 := by nlinarith [sq_nonneg δ]
  have h3 := Real.sqrt_le_sqrt hsum
  rwa [Real.sqrt_sq (by positivity : (0:ℝ) ≤ 5 * δ)] at h3

/-- The physical carrier has the supremum norm, so `coords` is norm-nonincreasing. -/
theorem norm_coords_le089 (y : E3) : ‖coords y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 (fun i => ?_)
  have := abs_coord_le089 y i
  simpa [coords, Real.norm_eq_abs] using this

/-- A crude but explicit bound on the tangential projection. -/
theorem norm_projTangent_le089 (u : sphere (0 : E3) 1) (x : E3) :
    ‖projTangent u x‖ ≤ 4 * ‖x‖ := by
  have hu : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  have hcoef : |∑ i : Fin 3, (u : E3) i * x i| ≤ 3 * ‖x‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin 3)), |(u : E3) i * x i| ≤ ‖x‖ := by
      intro i _
      rw [abs_mul]
      have h1 : |(u : E3) i| ≤ 1 := by simpa [hu] using abs_coord_le089 (u : E3) i
      have h2 : |x i| ≤ ‖x‖ := abs_coord_le089 x i
      nlinarith [abs_nonneg ((u : E3) i), abs_nonneg (x i), norm_nonneg x]
    calc ∑ i : Fin 3, |(u : E3) i * x i| ≤ ∑ _i : Fin 3, ‖x‖ := Finset.sum_le_sum this
      _ = 3 * ‖x‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
  have hsplit : projTangent u x = x - (∑ i : Fin 3, (u : E3) i * x i) • (u : E3) := rfl
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
  linarith

/-- **The sampled tangential direction, with its chain-rule factor `r` kept.** -/
theorem norm_sample_dir089 (r : ℝ) (u : sphere (0 : E3) 1) (j : Fin 3) :
    ‖coords (r • projTangent u (EuclideanSpace.single j (1:ℝ)))‖ ≤ 4 * |r| := by
  refine (norm_coords_le089 _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : ‖projTangent u (EuclideanSpace.single j (1:ℝ))‖
      ≤ 4 * ‖(EuclideanSpace.single j (1:ℝ) : E3)‖ :=
    norm_projTangent_le089 u _
  have h2 : ‖(EuclideanSpace.single j (1:ℝ) : E3)‖ = 1 := by
    simp [EuclideanSpace.norm_single]
  rw [h2] at h1
  nlinarith [abs_nonneg r, norm_nonneg (projTangent u (EuclideanSpace.single j (1:ℝ)))]

/-! ## 1.  The real/imaginary bridge to the accepted 088 field -/

theorem re_complexAt070089 (vR vI : SliceCorrection) (z : SpatialPoint) (j : Fin 24) :
    (complexAt070 vR vI z j).re = sliceCoefficient vR z (slot070 j) := by
  simp [complexAt070]

theorem im_complexAt070089 (vR vI : SliceCorrection) (z : SpatialPoint) (j : Fin 24) :
    (complexAt070 vR vI z j).im = sliceCoefficient vI z (slot070 j) := by
  simp [complexAt070]

/-- The real jet of the FIRST component is the real part of the `slotIdx070 s`
coordinate of the derivative of the accepted complex field. -/
theorem fderiv_slotFun_re089 (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI)
    (z x : SpatialPoint) (s : Slot) :
    fderiv ℝ (slotFun vR s) z x
      = ((fderiv ℝ (complexAt070 vR vI) z x) (slotIdx070 s)).re := by
  have hF : Differentiable ℝ (complexAt070 vR vI) :=
    (contDiff_complexAt070 vR vI hR hI).differentiable (by simp)
  set L : (Fin 24 → ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (slotIdx070 s)) with hL
  have hfun : slotFun vR s = fun q => L (complexAt070 vR vI q) := by
    funext q
    simp [hL, slotFun, re_complexAt070089, slot070_slotIdx070]
  have hcomp : HasFDerivAt (fun q => L (complexAt070 vR vI q))
      (L.comp (fderiv ℝ (complexAt070 vR vI) z)) z :=
    L.hasFDerivAt.comp z (hF z).hasFDerivAt
  rw [hfun, hcomp.fderiv]
  rfl

theorem fderiv_slotFun_im089 (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI)
    (z x : SpatialPoint) (s : Slot) :
    fderiv ℝ (slotFun vI s) z x
      = ((fderiv ℝ (complexAt070 vR vI) z x) (slotIdx070 s)).im := by
  have hF : Differentiable ℝ (complexAt070 vR vI) :=
    (contDiff_complexAt070 vR vI hR hI).differentiable (by simp)
  set L : (Fin 24 → ℂ) →L[ℝ] ℝ :=
    Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (slotIdx070 s)) with hL
  have hfun : slotFun vI s = fun q => L (complexAt070 vR vI q) := by
    funext q
    simp [hL, slotFun, im_complexAt070089, slot070_slotIdx070]
  have hcomp : HasFDerivAt (fun q => L (complexAt070 vR vI q))
      (L.comp (fderiv ℝ (complexAt070 vR vI) z)) z :=
    L.hasFDerivAt.comp z (hF z).hasFDerivAt
  rw [hfun, hcomp.fderiv]
  rfl

/-! ## 2.  The sampled value convergence -/

/-- Slot bridge for the sampled value of the FIRST component. -/
theorem value_slot_re089 (q : Pair084) (r : ℝ) (w : sphere (0 : E3) 1) (s : Slot) :
    V089 q.1 r w s = (complexAt070 q.1 q.2 (polarR r w) (slotIdx070 s)).re := by
  rw [re_complexAt070089, slot070_slotIdx070]
  rfl

theorem value_slot_im089 (q : Pair084) (r : ℝ) (w : sphere (0 : E3) 1) (s : Slot) :
    V089 q.2 r w s = (complexAt070 q.1 q.2 (polarR r w) (slotIdx070 s)).im := by
  rw [im_complexAt070089, slot070_slotIdx070]
  rfl

theorem sampled_value_unif089 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r) :
    UnifTo089 (fun N w => V089 (Fejer084 N p).1 r w) (V089 p.1 r)
      ∧ UnifTo089 (fun N w => V089 (Fejer084 N p).2 r w) (V089 p.2 r) := by
  constructor
  · intro ε hε
    filter_upwards [compact_c1_convergence088 p hp (C089 r) (isCompact_C089 r) (ε / 6)
      (by positivity)] with N hN w
    have hz := (hN (polarR r w) (mem_C089 r w)).1
    have key : ∀ s : Slot, |(V089 (Fejer084 N p).1 r w - V089 p.1 r w) s| ≤ ε / 6 := by
      intro s
      have he : (V089 (Fejer084 N p).1 r w - V089 p.1 r w) s
          = ((FN088 N p (polarR r w) - F088 p (polarR r w)) (slotIdx070 s)).re := by
        show V089 (Fejer084 N p).1 r w s - V089 p.1 r w s = _
        rw [value_slot_re089 (Fejer084 N p) r w s, value_slot_re089 p r w s]
        rfl
      rw [he]
      exact ((Complex.abs_re_le_norm _).trans (norm_le_pi_norm _ _)).trans hz.le
    have hfin := norm_le_of_slots089 (by positivity : (0:ℝ) ≤ ε / 6) key
    linarith
  · intro ε hε
    filter_upwards [compact_c1_convergence088 p hp (C089 r) (isCompact_C089 r) (ε / 6)
      (by positivity)] with N hN w
    have hz := (hN (polarR r w) (mem_C089 r w)).1
    have key : ∀ s : Slot, |(V089 (Fejer084 N p).2 r w - V089 p.2 r w) s| ≤ ε / 6 := by
      intro s
      have he : (V089 (Fejer084 N p).2 r w - V089 p.2 r w) s
          = ((FN088 N p (polarR r w) - F088 p (polarR r w)) (slotIdx070 s)).im := by
        show V089 (Fejer084 N p).2 r w s - V089 p.2 r w s = _
        rw [value_slot_im089 (Fejer084 N p) r w s, value_slot_im089 p r w s]
        rfl
      rw [he]
      exact ((Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ _)).trans hz.le
    have hfin := norm_le_of_slots089 (by positivity : (0:ℝ) ≤ ε / 6) key
    linarith

/-! ## 3.  The sampled tangential convergence -/

/-- The sampled tangential jet, written through the accepted fibre CLMs. -/
theorem T089_sum089 (v : SliceCorrection) (r : ℝ) (w : sphere (0 : E3) 1) :
    T089 v r w = ∑ jj : Fin 3, formActL (K jj) (derivPart (angularOutput v r w) jj) := by
  simp only [T089, tangentialTerm, formActL_apply]

/-- The slot of the `jj`-th derivative block IS the sampled spatial differential
applied to the tangential direction, WITH the chain-rule factor `r`. -/
theorem derivPart_slot089 (v : SliceCorrection) (r : ℝ) (w : sphere (0 : E3) 1)
    (jj : Fin 3) (s : Slot) :
    (derivPart (angularOutput v r w) jj) s
      = fderiv ℝ (slotFun v s) (polarR r w)
          (coords (r • projTangent w (EuclideanSpace.single jj (1:ℝ)))) := rfl

theorem sampled_tangential_unif089 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r) :
    UnifTo089 (fun N w => T089 (Fejer084 N p).1 r w) (T089 p.1 r)
      ∧ UnifTo089 (fun N w => T089 (Fejer084 N p).2 r w) (T089 p.2 r) := by
  set A : ℝ := ∑ jj : Fin 3, ‖formActL (K jj)‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun jj _ => norm_nonneg _)
  have hMpos : 0 < 20 * A * |r| + 1 := by positivity
  constructor
  · intro ε hε
    set e0 : ℝ := ε / (20 * A * |r| + 1) with he0
    have he0pos : 0 < e0 := by positivity
    filter_upwards [compact_c1_convergence088 p hp (C089 r) (isCompact_C089 r) e0 he0pos]
      with N hN w
    have hD := (hN (polarR r w) (mem_C089 r w)).2
    have hcore := KWFinal084.fejer_core084 N p hp
    have hblock : ∀ jj : Fin 3,
        ‖derivPart (angularOutput (Fejer084 N p).1 r w) jj
            - derivPart (angularOutput p.1 r w) jj‖ ≤ 5 * (e0 * (4 * |r|)) := by
      intro jj
      refine norm_le_of_slots089 (by positivity) (fun s => ?_)
      have he : (derivPart (angularOutput (Fejer084 N p).1 r w) jj
            - derivPart (angularOutput p.1 r w) jj) s
          = (((fderiv ℝ (FN088 N p) (polarR r w) - fderiv ℝ (F088 p) (polarR r w))
              (coords (r • projTangent w (EuclideanSpace.single jj (1:ℝ))))) (slotIdx070 s)).re := by
        show (derivPart (angularOutput (Fejer084 N p).1 r w) jj) s
            - (derivPart (angularOutput p.1 r w) jj) s = _
        rw [derivPart_slot089, derivPart_slot089,
          fderiv_slotFun_re089 (Fejer084 N p).1 (Fejer084 N p).2 hcore.1 hcore.2,
          fderiv_slotFun_re089 p.1 p.2 hp.1 hp.2]
        rfl
      rw [he]
      refine ((Complex.abs_re_le_norm _).trans (norm_le_pi_norm _ _)).trans ?_
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul hD.le (norm_sample_dir089 r w jj) (norm_nonneg _) he0pos.le
    have hsub : T089 (Fejer084 N p).1 r w - T089 p.1 r w
        = ∑ jj : Fin 3, formActL (K jj)
            (derivPart (angularOutput (Fejer084 N p).1 r w) jj
              - derivPart (angularOutput p.1 r w) jj) := by
      rw [T089_sum089, T089_sum089, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun jj _ => (map_sub _ _ _).symm)
    rw [hsub]
    have hbound : ‖∑ jj : Fin 3, formActL (K jj)
        (derivPart (angularOutput (Fejer084 N p).1 r w) jj
          - derivPart (angularOutput p.1 r w) jj)‖ ≤ A * (5 * (e0 * (4 * |r|))) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ jj ∈ (Finset.univ : Finset (Fin 3)),
          ‖formActL (K jj) (derivPart (angularOutput (Fejer084 N p).1 r w) jj
              - derivPart (angularOutput p.1 r w) jj)‖
            ≤ ‖formActL (K jj)‖ * (5 * (e0 * (4 * |r|))) := by
        intro jj _
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (hblock jj) (norm_nonneg _))
      exact (Finset.sum_le_sum this).trans (by rw [← Finset.sum_mul, ← hA])
    refine lt_of_le_of_lt hbound ?_
    have hkey : A * (5 * (e0 * (4 * |r|))) = (20 * A * |r|) * e0 := by ring
    rw [hkey]
    have hMne : (20 * A * |r| + 1) ≠ 0 := ne_of_gt hMpos
    have hMt : (20 * A * |r|) * e0 + e0 = ε := by rw [he0]; field_simp; ring
    linarith
  · intro ε hε
    set e0 : ℝ := ε / (20 * A * |r| + 1) with he0
    have he0pos : 0 < e0 := by positivity
    filter_upwards [compact_c1_convergence088 p hp (C089 r) (isCompact_C089 r) e0 he0pos]
      with N hN w
    have hD := (hN (polarR r w) (mem_C089 r w)).2
    have hcore := KWFinal084.fejer_core084 N p hp
    have hblock : ∀ jj : Fin 3,
        ‖derivPart (angularOutput (Fejer084 N p).2 r w) jj
            - derivPart (angularOutput p.2 r w) jj‖ ≤ 5 * (e0 * (4 * |r|)) := by
      intro jj
      refine norm_le_of_slots089 (by positivity) (fun s => ?_)
      have he : (derivPart (angularOutput (Fejer084 N p).2 r w) jj
            - derivPart (angularOutput p.2 r w) jj) s
          = (((fderiv ℝ (FN088 N p) (polarR r w) - fderiv ℝ (F088 p) (polarR r w))
              (coords (r • projTangent w (EuclideanSpace.single jj (1:ℝ))))) (slotIdx070 s)).im := by
        show (derivPart (angularOutput (Fejer084 N p).2 r w) jj) s
            - (derivPart (angularOutput p.2 r w) jj) s = _
        rw [derivPart_slot089, derivPart_slot089,
          fderiv_slotFun_im089 (Fejer084 N p).1 (Fejer084 N p).2 hcore.1 hcore.2,
          fderiv_slotFun_im089 p.1 p.2 hp.1 hp.2]
        rfl
      rw [he]
      refine ((Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ _)).trans ?_
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul hD.le (norm_sample_dir089 r w jj) (norm_nonneg _) he0pos.le
    have hsub : T089 (Fejer084 N p).2 r w - T089 p.2 r w
        = ∑ jj : Fin 3, formActL (K jj)
            (derivPart (angularOutput (Fejer084 N p).2 r w) jj
              - derivPart (angularOutput p.2 r w) jj) := by
      rw [T089_sum089, T089_sum089, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun jj _ => (map_sub _ _ _).symm)
    rw [hsub]
    have hbound : ‖∑ jj : Fin 3, formActL (K jj)
        (derivPart (angularOutput (Fejer084 N p).2 r w) jj
          - derivPart (angularOutput p.2 r w) jj)‖ ≤ A * (5 * (e0 * (4 * |r|))) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ jj ∈ (Finset.univ : Finset (Fin 3)),
          ‖formActL (K jj) (derivPart (angularOutput (Fejer084 N p).2 r w) jj
              - derivPart (angularOutput p.2 r w) jj)‖
            ≤ ‖formActL (K jj)‖ * (5 * (e0 * (4 * |r|))) := by
        intro jj _
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (hblock jj) (norm_nonneg _))
      exact (Finset.sum_le_sum this).trans (by rw [← Finset.sum_mul, ← hA])
    refine lt_of_le_of_lt hbound ?_
    have hkey : A * (5 * (e0 * (4 * |r|))) = (20 * A * |r|) * e0 := by ring
    rw [hkey]
    have hMne : (20 * A * |r| + 1) ≠ 0 := ne_of_gt hMpos
    have hMt : (20 * A * |r|) * e0 + e0 = ε := by rw [he0]; field_simp; ring
    linarith

/-! ## 4.  Uniform sup bounds for the ORIGINAL sampled jets -/

theorem continuous_V089 {v : SliceCorrection} (hv : SliceCore v) (r : ℝ) :
    Continuous (fun w : sphere (0 : E3) 1 => V089 v r w) :=
  valueOutput_continuous hv r

theorem continuous_T089 {v : SliceCorrection} (hv : SliceCore v) (r : ℝ) :
    Continuous (fun w : sphere (0 : E3) 1 => T089 v r w) := by
  have h : (fun w : sphere (0 : E3) 1 => T089 v r w)
      = fun w => ∑ jj : Fin 3, formActL (K jj) (derivPart (angularOutput v r w) jj) := by
    funext w; exact T089_sum089 v r w
  rw [h]
  refine continuous_finset_sum _ (fun jj _ => (formActL (K jj)).continuous.comp ?_)
  have h2 : (fun w : sphere (0 : E3) 1 => derivPart (angularOutput v r w) jj)
      = fun w : sphere (0 : E3) 1 => (WithLp.equiv 2 (Slot → ℝ)).symm
          (fun s : Slot => angularDeriv (slotFun v s) w r jj) := rfl
  rw [h2]
  exact (PiLp.continuous_equiv_symm 2 (fun _ : Slot => ℝ)).comp
    (continuous_pi (fun s => continuous_angularDeriv_slotFun hv s r jj))

theorem sampled_bounds089 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ SupBound089 (V089 p.1 r) B ∧ SupBound089 (V089 p.2 r) B
      ∧ SupBound089 (T089 p.1 r) B ∧ SupBound089 (T089 p.2 r) B := by
  obtain ⟨B1, hB1⟩ := (isCompact_range ((continuous_V089 hp.1 r).norm)).bddAbove
  obtain ⟨B2, hB2⟩ := (isCompact_range ((continuous_V089 hp.2 r).norm)).bddAbove
  obtain ⟨B3, hB3⟩ := (isCompact_range ((continuous_T089 hp.1 r).norm)).bddAbove
  obtain ⟨B4, hB4⟩ := (isCompact_range ((continuous_T089 hp.2 r).norm)).bddAbove
  refine ⟨max 0 (max (max B1 B2) (max B3 B4)), le_max_left _ _, ?_, ?_, ?_, ?_⟩
  · intro w
    exact le_trans (hB1 ⟨w, rfl⟩) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_max_right _ _))
  · intro w
    exact le_trans (hB2 ⟨w, rfl⟩) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_max_right _ _))
  · intro w
    exact le_trans (hB3 ⟨w, rfl⟩) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _))
  · intro w
    exact le_trans (hB4 ⟨w, rfl⟩) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _))

end KWJetsA089
