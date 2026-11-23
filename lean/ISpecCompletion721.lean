import AngularWitness718
import Mathlib.Topology.MetricSpace.Completion

set_option autoImplicit false
noncomputable section
namespace KWKerRealISpec721
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open Set MeasureTheory UniformSpace
open scoped ContDiff Topology RealInnerProductSpace

abbrev JetL2 := PiLp 2 (fun _ : Fin 4 => AngularL2)

noncomputable def derivativeL2 (xi : Core) (i : Fin 3) : AngularL2 :=
  continuousL2 (fun p => nablaS xi p i) (nablaS_continuous xi i)

noncomputable def coreJet (xi : Core) : JetL2 :=
  (WithLp.equiv 2 (Fin 4 → AngularL2)).symm
    ![coreL2 xi, derivativeL2 xi 0, derivativeL2 xi 1, derivativeL2 xi 2]

theorem coreJet_mass (xi : Core) : coreJet xi 0 = coreL2 xi := rfl

theorem derivativeL2_norm_sq (xi : Core) (i : Fin 3) :
    ‖derivativeL2 xi i‖^2 = ∫ p : Sphere, ‖nablaS xi p i‖^2 ∂area := by
  rw [← real_inner_self_eq_norm_sq]
  exact (continuousL2_inner _ _ (nablaS_continuous xi i) (nablaS_continuous xi i)).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _))

theorem coreJet_norm_sq (xi : Core) : ‖coreJet xi‖^2 = mass2 xi + energy2 xi := by
  rw [PiLp.norm_sq_eq_of_L2]
  change ‖coreL2 xi‖^2 + (‖derivativeL2 xi 0‖^2 +
    (‖derivativeL2 xi 1‖^2 + (‖derivativeL2 xi 2‖^2 + 0))) = _
  rw [← real_inner_self_eq_norm_sq, coreL2_inner, corePairing_self]
  simp only [derivativeL2_norm_sq]
  unfold energy2
  rw [integral_finset_sum _ (fun i _ =>
    ((nablaS_continuous xi i).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simp [Fin.sum_univ_succ, add_assoc]

/-- The premise is exactly the inherited 717 literature row, not a new
analytic guard. Source II.2.9 uses energy alone; the frozen card asks for the
inhomogeneous norm. This is the explicit comparison between them. -/
theorem coreJet_source_comparison (h : IAngular) (xi : Core) :
    energy2 xi ≤ ‖coreJet xi‖^2 ∧ ‖coreJet xi‖^2 ≤ (3/2 : ℝ) * energy2 xi := by
  have hm := mass2_nonneg xi
  have hp := (h xi).1
  rw [coreJet_norm_sq]
  constructor <;> linarith

theorem nablaS_zero (p : Sphere) (i : Fin 3) : nablaS zeroCore p i = 0 := by
  rw [nablaS_with_any_extension zeroCore (contDiff_const (c := (0 : V))) (fun _ => rfl)]
  simp only [fderiv_const, ContinuousLinearMap.zero_apply, zeroCore]
  have ha : diagonalAd (connection p (tangentProjection p (sigma i))) 0 = 0 := by
    ext ⟨r,j⟩
    fin_cases j <;> simp [diagonalAd, taubesBracket]
  exact zero_add _ |>.trans ha

theorem derivativeL2_zero (i : Fin 3) : derivativeL2 zeroCore i = 0 := by
  have hsq : ‖derivativeL2 zeroCore i‖^2 = 0 := by
    rw [derivativeL2_norm_sq]
    simp only [nablaS_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

theorem coreJet_zero : coreJet zeroCore = 0 := by
  ext i
  fin_cases i <;> simp [coreJet, coreL2_zero, derivativeL2_zero]

theorem coreL2_injective : Function.Injective coreL2 := by
  intro xi eta heq
  have hae : xi.val =ᵐ[area] eta.val := by
    unfold coreL2 continuousL2 at heq
    exact (MemLp.toLp_eq_toLp_iff _ _).mp heq
  apply Subtype.ext
  funext p
  by_cases hp : p ∈ upper
  · by_contra hne
    have hopen : IsOpen ({q : Sphere | xi.val q ≠ eta.val q} ∩ upper) :=
      (isOpen_ne_fun (core_continuous xi) (core_continuous eta)).inter upper_open
    have hpos := roundArea_pos_of_isOpen hopen ⟨p, hne, hp⟩
    have hz : area {q : Sphere | xi.val q ≠ eta.val q} = 0 := ae_iff.mp hae
    rw [area, Measure.restrict_apply' upper_open.measurableSet] at hz
    rw [hz] at hpos
    exact (lt_irrefl 0) hpos
  · have hxi : xi.val p = 0 := by
      by_contra hn
      exact hp (xi.property.2.2 (subset_closure hn))
    have heta : eta.val p = 0 := by
      by_contra hn
      exact hp (eta.property.2.2 (subset_closure hn))
    exact hxi.trans heta.symm

theorem coreJet_injective : Function.Injective coreJet := by
  intro xi eta he
  apply coreL2_injective
  exact congrArg (fun z : JetL2 => z 0) he

/-- The fixed Core with its inhomogeneous covariant H metric. The four L2
coordinates give the SUM of mass and energy; no Pi sup norm is substituted. -/
structure CoreH where
  toCore : Core

instance : PseudoMetricSpace CoreH :=
  PseudoMetricSpace.induced (fun x : CoreH => coreJet x.toCore) inferInstance

noncomputable instance : Zero CoreH := ⟨⟨zeroCore⟩⟩

/-- Separated metric completion of the fixed compact Core with the jet metric.
No operator extension, source Hardy inequality, or spectral exclusion is
postulated by this definition. -/
abbrev HS := UniformSpace.Completion CoreH

noncomputable def ofCore (xi : Core) : HS := (⟨xi⟩ : CoreH)

noncomputable instance : Zero HS := ⟨ofCore zeroCore⟩

theorem coreL2_lipschitz : LipschitzWith 1 (fun x : CoreH => coreL2 x.toCore) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (coreL2 x.toCore) (coreL2 y.toCore) ≤ 1 * dist (coreJet x.toCore) (coreJet y.toCore)
  simpa only [one_mul, dist_eq_norm, PiLp.sub_apply, coreJet_mass] using
    (PiLp.norm_apply_le (coreJet x.toCore - coreJet y.toCore) (0 : Fin 4))

/-- Canonical map to the very same round L2 as in 718. -/
noncomputable def inclusion : HS → AngularL2 :=
  UniformSpace.Completion.extension (fun x : CoreH => coreL2 x.toCore)

theorem inclusion_ofCore (xi : Core) : inclusion (ofCore xi) = coreL2 xi :=
  UniformSpace.Completion.extension_coe coreL2_lipschitz.uniformContinuous ⟨xi⟩

theorem inclusion_continuous : Continuous inclusion :=
  UniformSpace.Completion.continuous_extension

theorem inclusion_zero : inclusion 0 = 0 := by
  exact (inclusion_ofCore zeroCore).trans coreL2_zero

theorem HS_witness_nonzero : ofCore coreWitness ≠ 0 := by
  intro h
  have he := congrArg inclusion h
  rw [inclusion_ofCore, inclusion_zero] at he
  exact coreL2_witness_nonzero he

theorem completion_dist (xi eta : Core) :
    dist (ofCore xi) (ofCore eta) = dist (coreJet xi) (coreJet eta) :=
  UniformSpace.Completion.dist_eq (⟨xi⟩ : CoreH) ⟨eta⟩

theorem ofCore_injective : Function.Injective ofCore := by
  intro xi eta heq
  have hd := completion_dist xi eta
  rw [heq, dist_self] at hd
  exact coreJet_injective (dist_eq_zero.mp hd.symm)

theorem completion_norm_sq (xi : Core) :
    dist (ofCore xi) 0 ^ 2 = mass2 xi + energy2 xi := by
  change dist (ofCore xi) (ofCore zeroCore) ^ 2 = _
  rw [completion_dist, coreJet_zero, dist_zero_right, coreJet_norm_sq]

theorem inclusion_lipschitz : LipschitzWith 1 inclusion :=
  coreL2_lipschitz.completion_extension

theorem completion_complete : CompleteSpace HS := inferInstance

theorem completion_dense : DenseRange (fun x : CoreH => (x : HS)) :=
  UniformSpace.Completion.denseRange_coe

theorem noEigenvalues_inclusion_false :
    ¬ KWKerRealImports715.NoEigenvalues inclusion inclusion := by
  intro h
  have hz := h 1 (by norm_num) (by norm_num) (ofCore coreWitness) (by simp)
  exact HS_witness_nonzero hz

end KWKerRealISpec721
