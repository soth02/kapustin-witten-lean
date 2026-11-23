import Input3CutEnergyPropagation
open Set Filter MeasureTheory KWTargetPerturbation KWMW268 KWMW272
open Input3PhysicalKernel (pt pt_height)
open Input3AllPeriodSeparation (Space)
open CubeOrthogonality1160 (Q Q_eq)
set_option autoImplicit false
noncomputable section
namespace Input3EnergyDivergence

def low (k : ℕ) (s : ℝ) : Point := pt (fun _ => -a k) s
def high (k : ℕ) (t : ℝ) : Point := pt (fun _ => a k) t
abbrev ClosedBox (k : ℕ) (s t : ℝ) := Icc (low k s) (high k t)
def openBox (k : ℕ) (s t : ℝ) := univ.pi (fun i => Ioo (low k s i) (high k t i))

theorem low_front (k : ℕ) (s : ℝ) (j : Fin 3) : low k s j.castSucc= -a k := by simp only [low,pt,Fin.snoc_castSucc]
theorem high_front (k : ℕ) (t : ℝ) (j : Fin 3) : high k t j.castSucc=a k := by simp only [high,pt,Fin.snoc_castSucc]
theorem low_last (k : ℕ) (s : ℝ) : low k s (Fin.last 3)=s := pt_height ..
theorem high_last (k : ℕ) (t : ℝ) : high k t (Fin.last 3)=t := pt_height ..
theorem corners (k : ℕ) {s t : ℝ} (h : s≤t) : low k s≤high k t := by
  intro i;refine Fin.lastCases h (fun j => ?_) i
  rw [low_front,high_front];linarith [a_pos k]

theorem box_slab {k : ℕ} {s t : ℝ} (hs : 0<s) (ht : t<4) : ClosedBox k s t ⊆ Slab :=
  fun _ hp => ⟨hs.trans_le (hp.1 3),(hp.2 3).trans_lt ht⟩

theorem open_chart {k : ℕ} {s t : ℝ} (hs : 0<s) (ht : t<4) : openBox k s t ⊆ Q0box k := by
  intro p hp
  have h (i : Fin 4) := hp i (mem_univ i)
  refine ⟨fun j => ?_,hs.trans (h 3).1,(h 3).2.trans ht⟩
  simpa only [low_front,high_front,mem_Ioo] using h j.castSucc

theorem open_ae (k : ℕ) (s t : ℝ) : openBox k s t =ᵐ[volume] ClosedBox k s t := by
  rw [volume_pi];exact Measure.univ_pi_Ioo_ae_eq_Icc

theorem opposite (k : ℕ) (j : Fin 3) (x : Space) :
    j.castSucc.insertNth (a k) x = (j.castSucc.insertNth (-a k) x : Point)+Pi.single j.castSucc (2*a k) := by
  ext i
  refine j.castSucc.succAboveCases ?_ (fun v => ?_) i
  · simp;ring
  · simp [Pi.single_apply,Fin.succAbove_ne]

theorem face_mem {k : ℕ} {s t : ℝ} (hst : s≤t) (i : Fin 4) {x : Space}
    (hx : x∈Icc ((low k s) ∘ i.succAbove) ((high k t) ∘ i.succAbove)) :
    i.insertNth (low k s i) x∈ClosedBox k s t := by
  constructor
  · intro j;refine i.succAboveCases (by simp) (fun l => ?_) j
    simpa only [Fin.insertNth_apply_succAbove] using hx.1 l
  · intro j;refine i.succAboveCases (by simpa using corners k hst i) (fun l => ?_) j
    simpa only [Fin.insertNth_apply_succAbove] using hx.2 l

theorem face_box (k : ℕ) (s t : ℝ) :
    Q (a k) =ᵐ[volume] Icc ((low k s) ∘ (Fin.last 3).succAbove) ((high k t) ∘ (Fin.last 3).succAbove) := by
  have eu : (high k t) ∘ (Fin.last 3).succAbove=fun _ => a k := funext fun j => by
    rw [Function.comp_apply,Fin.succAbove_last];exact high_front .. 
  have el : (low k s) ∘ (Fin.last 3).succAbove=fun _ => -a k := funext fun j => by
    rw [Function.comp_apply,Fin.succAbove_last];exact low_front ..
  rw [eu,el,Q_eq,volume_pi];exact Measure.univ_pi_Ioo_ae_eq_Icc

end Input3EnergyDivergence
