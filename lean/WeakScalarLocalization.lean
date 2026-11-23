import WeakScalarLocalIntegrability

/-! Actual localization of the original distributional field derivative.
The cutoff product term is retained with its positive sign. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakScalar
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3CoreIBP
open KWA3WeakProduct KWA3LocalSmoothTests MeasureTheory Set Filter
open scoped ContDiff

def cutoffValue (chi : Point→ℝ) (v : Correction) (a : Slot) (p : Point) : ℝ :=
  chi p*coefficient v p a

def cutoffDerivative (chi : Point→ℝ) (v : Correction)
    (dv : Point→Fin 4→Slot→ℝ) (a : Slot) (i : Fin 4) (p : Point) : ℝ :=
  chi p*dv p i a+D chi i p*coefficient v p a

theorem cutoff_value_support (chi : Point→ℝ) (v : Correction) (a : Slot) :
    Function.support (cutoffValue chi v a)⊆tsupport chi := by
  intro p hp
  by_contra hn
  exact hp (by simp [cutoffValue,scalar_cutoff_zero chi p hn])

theorem cutoff_derivative_support (chi : Point→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (v : Correction)
    (dv : Point→Fin 4→Slot→ℝ) (a : Slot) (i : Fin 4) :
    Function.support (cutoffDerivative chi v dv a i)⊆tsupport chi := by
  intro p hp
  by_contra hn
  exact hp (by simp [cutoffDerivative,scalar_cutoff_zero chi p hn,
    scalar_cutoff_derivative_zero chi hc i p hn])

theorem compact_weak_scalar_localization (chi : Point→ℝ) (hchi : scalarTest chi)
    (v : Correction) (dv : Point→Fin 4→Slot→ℝ) (hw : HasWeakDerivatives v dv)
    (a : Slot)
    (hv : ∀K : Set Point,IsCompact K→K⊆halfSpace→
      MemLp (fun p=>coefficient v p a) 2 (halfSpaceMeasure.restrict K))
    (hdv : ∀K : Set Point,IsCompact K→K⊆halfSpace→∀i,
      MemLp (fun p=>dv p i a) 2 (halfSpaceMeasure.restrict K)) :
    CompactWeakScalar (cutoffValue chi v a) (cutoffDerivative chi v dv a) (tsupport chi) := by
  let K := tsupport chi
  have hK : IsCompact K := hchi.2.1
  have hKH : K⊆halfSpace := hchi.2.2
  have hvL : IntegrableOn (fun p=>coefficient v p a) K :=
    compact_local_l2_integrable K hK hKH _ (hv K hK hKH)
  have hdvL (i : Fin 4) : IntegrableOn (fun p=>dv p i a) K :=
    compact_local_l2_integrable K hK hKH _ (hdv K hK hKH i)
  have hchiS : Function.support chi⊆K := subset_tsupport chi
  have hdchiS (i : Fin 4) : Function.support (D chi i)⊆K := by
    intro p hp
    by_contra hn
    exact hp (scalar_cutoff_derivative_zero chi hchi.1 i p hn)
  have hVal : Integrable (cutoffValue chi v a) :=
    local_compact_multiplier_integrable K hK _ chi hvL hchi.1.continuous hchiS
  have hDer (i : Fin 4) : Integrable (cutoffDerivative chi v dv a i) :=
    (local_compact_multiplier_integrable K hK _ chi (hdvL i) hchi.1.continuous hchiS).add
      (local_compact_multiplier_integrable K hK _ (D chi i) hvL (D_smooth chi hchi.1 i).continuous (hdchiS i))
  refine ⟨hK,hVal,hDer,cutoff_value_support chi v a,cutoff_derivative_support chi hchi.1 v dv a,?_⟩
  intro phi hphi _hphic i
  have hTest := scalarTest_mul phi hphi.contDiffOn chi hchi
  have he := (hw (fun p=>phi p*chi p) hTest i a).2.2
  let A : Point→ℝ := fun p=>chi p*coefficient v p a*D phi i p
  let B : Point→ℝ := fun p=>D chi i p*coefficient v p a*phi p
  let C : Point→ℝ := fun p=>chi p*dv p i a*phi p
  have hA : Integrable A := by
    have h := local_compact_multiplier_integrable K hK _ (fun p=>chi p*D phi i p)
      hvL (hchi.1.continuous.mul (D_smooth phi hphi i).continuous) (by
        intro p hp; by_contra hn; exact hp (by simp [scalar_cutoff_zero chi p hn]))
    convert h using 1
    funext p; dsimp [A]; ring
  have hB : Integrable B := by
    have h := local_compact_multiplier_integrable K hK _ (fun p=>D chi i p*phi p)
      hvL ((D_smooth chi hchi.1 i).continuous.mul hphi.continuous) (by
        intro p hp; by_contra hn
        exact hp (by simp [scalar_cutoff_derivative_zero chi hchi.1 i p hn]))
    convert h using 1
    funext p; dsimp [B]; ring
  have hC : Integrable C := by
    have h := local_compact_multiplier_integrable K hK _ (fun p=>chi p*phi p)
      (hdvL i) (hchi.1.continuous.mul hphi.continuous) (by
        intro p hp; by_contra hn; exact hp (by simp [scalar_cutoff_zero chi p hn]))
    convert h using 1
    funext p; dsimp [C]; ring
  have heq : (fun p=>coefficient v p a*D (fun q=>phi q*chi q) i p)
      =ᵐ[halfSpaceMeasure] (fun p=>A p+B p) := by
    filter_upwards [ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with p hp
    rw [D_mul_on phi hphi.contDiffOn chi hchi i p hp]
    dsimp [A,B]
    ring
  have heqR : (fun p=>dv p i a*(phi p*chi p))=C := by funext p; dsimp [C]; ring
  have hAH : Integrable A halfSpaceMeasure := hA.integrableOn
  have hBH : Integrable B halfSpaceMeasure := hB.integrableOn
  rw [integral_congr_ae heq,integral_add hAH hBH,heqR] at he
  have hzA : ∀p,p∉halfSpace→A p=0 := by
    intro p hp
    have hn : p∉K := fun hk=>hp (hKH hk)
    simp [A,scalar_cutoff_zero chi p hn]
  have hzB : ∀p,p∉halfSpace→B p=0 := by
    intro p hp
    have hn : p∉K := fun hk=>hp (hKH hk)
    simp [B,scalar_cutoff_derivative_zero chi hchi.1 i p hn]
  have hzC : ∀p,p∉halfSpace→C p=0 := by
    intro p hp
    have hn : p∉K := fun hk=>hp (hKH hk)
    simp [C,scalar_cutoff_zero chi p hn]
  rw [halfspace_integral_eq_full A hzA,halfspace_integral_eq_full B hzB,
    halfspace_integral_eq_full C hzC] at he
  have hd : (fun p=>cutoffDerivative chi v dv a i p*phi p)=fun p=>C p+B p := by
    funext p
    dsimp [cutoffDerivative,C,B]
    ring
  change (∫p,A p)=_
  rw [hd,integral_add hC hB]
  linarith

end KWWeakScalar
