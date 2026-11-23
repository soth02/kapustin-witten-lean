import Input3ModalDerivativeRows

open KWTargetPerturbation GmOffDiagSym159 Input3SeparatedKernel Input3ModeJump
open Input3PhysicalKernel Input3SourceCutoffs Input3SourceModes Input3FiniteSourceAction
open Input3SourceInverse MeasureTheory Set CubeOrthogonality1160
open scoped Matrix ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace Input3PairedImage

theorem distinct (n : Lattice) (hn : n ≠ 0) : n ≠ -n := by
  intro e
  apply hn
  funext j
  have h : n j = -n j := congrFun e j
  change n j = 0
  omega

theorem conjugate_coeff (i : Fin 5) (y s : ℝ) (n : Lattice) (k l : Fin 24) :
    coeff i y s (-n) k l = conj (coeff i y s n k l) := by
  have e := GmConjCoef266.conj_coef266 GmConjSymbol266.xi_neg266 GmConjSymbol266.conj_Hn266
    (GmConjKernel266.conj_kPlus266 GmConjSymbol266.lam_neg266 GmConjSymbol266.conj_Tn266)
    (GmConjKernel266.conj_kMinus266 GmConjSymbol266.lam_neg266 GmConjSymbol266.conj_Tn266)
    i (y,s) (-n)
  simpa only [neg_neg] using (congrFun (congrFun e k) l).symm

noncomputable def half (g : ℝ → V) (s : ℝ) (k : Fin 24) : ℂ := (1/2:ℂ) * g s k

noncomputable def partner (g : ℝ → V) (s : ℝ) (k : Fin 24) : ℂ := (1/2:ℂ) * conj (g s k)

theorem terms (i : Fin 5) (n : Lattice) (y : ℝ) (g : ℝ → V) (k : Fin 24) (s : ℝ) :
    modeTerm i n y (half g) k s = (1/2:ℂ) * modeTerm i n y g k s ∧
    modeTerm i (-n) y (partner g) k s = (1/2:ℂ) * conj (modeTerm i n y g k s) := by
  constructor <;> simp only [modeTerm, Matrix.mulVec, dotProduct, half, partner, conjugate_coeff,
    map_mul, map_sum, Complex.conj_ofReal, Finset.mul_sum]
  all_goals
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem join_pair (n : Lattice) (z : Tangent) (v : ℂ) :
    (phase 3 n z * (1/2 * v) + phase 3 (-n) z * (1/2 * conj v)) =
      ((phase 3 n z * v).re : ℂ) := by
  rw [← Input3LocalFourierL2.phase_neg, Complex.re_eq_add_conj, map_mul]
  ring

theorem real_action (n : Lattice) (hn : n ≠ 0) (g : ℝ → V) (h : Point → KWFmu370.St)
    (hc : ContinuousOn h KWMW272.Slab) (hP : KWGraph545.PeriodicInterior 0 h) {C : ℝ}
    (hC : 0 ≤ C) (hR : KWFprime255.RhoBound C h) (i : Fin 5) (x : Tangent) (y : ℝ)
    (hp : pt x y ∈ KWMW268.Q0box 0) (k : Fin 24)
    (hexp : ∀ s ∈ Ioo (0:ℝ) 4, ∀ z, pt z s ∈ KWMW268.Q0box 0 → ∀ l,
      coord l (h (pt z s)) = ((phase 3 n z * g s l).re : ℂ)) :
    coord k (action i h (pt x y)) = ((phase 3 n x * applied i n y g k).re : ℂ) := by
  classical
  let S : Finset Lattice := {n,-n}
  let c : Lattice → ℝ → V := fun m => if m=n then half g else partner g
  have hd := distinct n hn
  have pairSum (f : Lattice → ℂ) : (∑ m ∈ S, f m) = f n + f (-n) := by simp [S,hd]
  have cp : c n = half g := by simp [c]
  have cm : c (-n) = partner g := by simp [c,Ne.symm hd]
  have hfin : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 4), ∀ᵐ z ∂volume.restrict Dcell,
      ∀ l, coord l (h (pt z s)) = ∑ m ∈ S, c m s l * phase 3 m z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [← cube_eq_Dcell]
    filter_upwards [ae_restrict_mem (measurableSet_Q 3)] with z hz
    intro l
    have hzQ : pt z s ∈ KWMW268.Q0box 0 := by
      refine ⟨fun j => ?_,(pt_height _ _) ▸ hs⟩
      simpa [KWMW268.a,pt,Fin.snoc_castSucc] using hz j
    rw [hexp s hs z hzQ, pairSum, cp, cm, ← join_pair]
    unfold half partner
    ring
  rw [(spectral_action S c h hc hP hC hR i x y hp k hfin).2, pairSum, cp, cm]
  simp_rw [(terms i n y g k _).1, (terms i n y g k _).2]
  rw [integral_const_mul,integral_const_mul,integral_conj,join_pair]
  have hs := (pt_slab x y).1 (show pt x y ∈ KWMW272.Slab from hp.2)
  by_cases hi : i=4
  · simp [applied,hi,hexp y hs x hp,mul_add]
  · simp [applied,hi]

end Input3PairedImage
