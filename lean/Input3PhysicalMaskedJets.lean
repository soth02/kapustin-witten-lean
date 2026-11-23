import Input3PeriodSixRemoteStation
import Input3WindowVanishingError
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370 GmOffDiagSym159
open Input3AllPeriodSeparation (profile Label Space)
open Input3OriginalProjectors (band)
open Input3AllPeriod (generator horizontal)
open Input3ForcedFlux (forcingModes)
open Input3EnergyDivergence (character character_slot character_diff frequencyRow)
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
open CubeOrthogonality1160 (phase)
open scoped Topology Matrix
set_option autoImplicit false
noncomputable section
namespace Input3MaskedJets

def term (n : Label) (w : ℝ→Fin 24→ℂ) (l : Fin 24) (p : Point) :=
  character 0 (-n) p * w (p 3) l

def read (S : Finset Label) (m : Label→ℂ) (U : Point→St) (l : Fin 24) (p : Point) :=
  ∑ n∈S, m n*term n (fun t => profile 0 U t n) l p

def row (S : Finset Label) (m : Label→ℂ) (U : Point→St) (l : Fin 24) (i : Fin 5) (p : Point) :=
  ∑ n∈S, m n*character 0 (-n) p*((mult i 1 n (p 3)).mulVec (profile 0 U (p 3) n) l)

def source (S : Finset Label) (m : Label→ℂ) (F : Point→St) (l : Fin 24) (p : Point) :=
  ∑ n∈S, m n*character 0 (-n) p*forcingModes 0 n F (p 3) l

theorem phi (n : Label) (p : Point) : character 0 (-n) p=phase 3 n (horizontal p) := by
  simp only [character,neg_neg,show a 0=3 by norm_num [a]]

theorem term_diff {p : Point} {w : ℝ→Fin 24→ℂ} {dw : Fin 24→ℂ} (hd : HasDerivAt w dw (p 3))
    (n : Label) (l : Fin 24) : DifferentiableAt ℝ (term n w l) p := by
  apply (character_diff 0 (-n) p).mul
  exact (hasDerivAt_pi.mp hd l).differentiableAt.comp p (differentiableAt_apply (𝕜:=ℝ) (3:Fin 4) p)

theorem term_slot {p : Point} {w : ℝ→Fin 24→ℂ} {dw : Fin 24→ℂ} (hd : HasDerivAt w dw (p 3))
    (n : Label) (l : Fin 24) (i : Fin 4) :
    fderiv ℝ (term n w l) p (Pi.single i 1) =
      frequencyRow 0 (-n) i*character 0 (-n) p*w (p 3) l+
      character 0 (-n) p*(((Pi.single i 1 : Point) 3:ℝ):ℂ)*dw l := by
  have hp := (hasDerivAt_pi.mp hd l).hasFDerivAt.comp p (hasFDerivAt_apply (𝕜:=ℝ) (3:Fin 4) p)
  have H := (character_diff 0 (-n) p).hasFDerivAt.mul hp
  change fderiv ℝ (fun q => character 0 (-n) q*((fun s : ℝ => w s l) ∘ (fun v : Point => v 3)) q) p _=_
  rw [H.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,ContinuousLinearMap.one_apply,
    Function.comp_apply,character_slot,Complex.real_smul,smul_eq_mul]
  ring

theorem tangential_factor (n : Label) (j : Fin 3) (y : ℝ) (w : Fin 24 → ℂ) (l : Fin 24) :
    (mult j.castSucc.succ 1 n y).mulVec w l=(y:ℂ)*frequencyRow 0 (-n) j.castSucc*w l := by
  have h (j : Fin 3) : Input3AllPeriod.frequency 0 n j=xi n j := by
    rw [Input3AllPeriod.frequency_scale]
    norm_num [Input3AllPeriod.scale,a]
  simp only [frequencyRow,Fin.snoc_castSucc,neg_neg,h]
  fin_cases j <;> simp [mult,Matrix.smul_mulVec_assoc] <;> left <;> ring

theorem normal_factor (n : Label) {y : ℝ} (hy : 0<y) (w : Fin 24→ℂ) :
    (mult 4 1 n y).mulVec w=(y:ℂ) • (generator 0 n y).mulVec w := by
  have h : Input3AllPeriod.symbol 0 n=Hn n := by rw [Input3AllPeriod.symbol_scale];norm_num [Input3AllPeriod.scale,a]
  have e : (y:ℂ) • generator 0 n y=Ac+(y:ℂ) • Hn n := by
    rw [generator,h,smul_add,smul_smul,Complex.ofReal_inv,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hy.ne'),one_smul]
  rw [←Matrix.smul_mulVec_assoc,e]
  simp [mult]

theorem read_slot {U F : Point→St} (hD : DifferentiableOn ℝ U Slab) (hp : PeriodicInterior 0 U)
    (hc : ContinuousOn F Slab) (he : EqOn (lphysSlab U) F (Q0box 0))
    (S : Finset Label) (m : Label→ℂ) (l : Fin 24) {p : Point} (hS : p∈Slab) (i : Fin 4) :
    (p 3:ℂ) * fderiv ℝ (read S m U l) p (Pi.single i 1) =
      row S m U l i.succ p + (if i=3 then (p 3:ℂ)*source S m F l p else 0) := by
  have hd (n : Label) := Input3ForcedFlux.physical_ode 0 n hD hp hc he hS
  let T (n : Label) := term n (fun t => profile 0 U t n) l
  have D (n : Label) : DifferentiableAt ℝ (T n) p := term_diff (hd n) n l
  have cs (n : Label) : fderiv ℝ (fun q => m n*T n q) p (Pi.single i 1)=m n*fderiv ℝ (T n) p (Pi.single i 1) := by
    have H := (hasFDerivAt_const (𝕜:=ℝ) (m n) p).mul (D n).hasFDerivAt
    rw [H.fderiv]
    simp
  change (p 3:ℂ)*fderiv ℝ (fun q => ∑ n∈S, m n*T n q) p (Pi.single i 1)=_
  have Hsum := HasFDerivAt.sum (fun n (_ : n∈S) => ((differentiableAt_const (c:=m n)).mul (D n)).hasFDerivAt)
  rw [Hsum.fderiv,ContinuousLinearMap.sum_apply,Finset.mul_sum]
  simp_rw [cs]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [if_pos (show Fin.last 3=(3:Fin 4) from rfl),show (Fin.last 3).succ=(4:Fin 5) from rfl,row,source,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [T]
    rw [term_slot (hd n),normal_factor n hS.1]
    have hx : (Pi.single (Fin.last 3) 1:Point) 3=1 := Pi.single_eq_same _ _
    simp only [frequencyRow,Fin.snoc_last,zero_mul,zero_add,hx,Complex.ofReal_one,mul_one,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,forcingModes]
    ring
  · simp only [if_neg (show j.castSucc≠(3:Fin 4) from (Fin.castSucc_lt_last j).ne),add_zero,row]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [T]
    rw [term_slot (hd n),tangential_factor]
    have hx : (Pi.single j.castSucc 1:Point) 3=0 := Pi.single_eq_of_ne (show (3:Fin 4)≠j.castSucc from (Fin.castSucc_lt_last j).ne') _
    simp only [hx,Complex.ofReal_zero,mul_zero,zero_mul,add_zero]
    ring

end Input3MaskedJets
