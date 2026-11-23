import Input3RemoteSeparatedWindow
import Input3MaskedGreenEntry
import Input3PhysicalMaskedJets
open Set Filter MeasureTheory CubeOrthogonality1160 Input3AllPeriodSeparation
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370 GmOffDiagSym159 GmOffDiagOverlap159
open Input3PhysicalKernel (pt pt_height disp)
open Input3AllPeriod (horizontal)
open Input3ContinuousWindow (box window)
open Input3MaskedGreen
open scoped BigOperators Topology Matrix
set_option autoImplicit false
noncomputable section
namespace Input3RemoteJump

theorem source_formula (T : ℕ) {G : Point→St} (hc : ContinuousOn G Slab) (l : Fin 24) {q : Point} (hq : q∈Slab) :
    Input3MaskedJets.source (box T) (fun n => (window T n:ℂ)) G l q =
      ∫ z in Q 3, (∑ n∈box T, (window T n:ℂ)*((1/216:ℂ)*ephase (horizontal q-z) n)) * packed (G (pt z (q 3))) l := by
  have h := slice_formula (box T) (fun n => (window T n:ℂ)) (fun _ => (1:M24)) hc hq (horizontal q) l
  simp only [Matrix.one_mulVec] at h
  simp only [Input3MaskedJets.source,Input3MaskedJets.phi]
  rw [←h]
  · unfold innerSymbol
    apply setIntegral_congr_fun (measurableSet_Q 3)
    intro z _
    have eq : symbolMatrix (box T) (fun n => (window T n:ℂ)) (fun _ => (1:M24)) (horizontal q-z) =
        (∑ n∈box T, (window T n:ℂ)*((1/216:ℂ)*ephase (horizontal q-z) n)) • (1:M24) := by
      ext i j
      simp only [symbolMatrix,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _;ring
    dsimp only
    rw [eq,Matrix.smul_mulVec_assoc,Matrix.one_mulVec];rfl

theorem compact_source {G : Point→St} (hc : ContinuousOn G Slab) {a : ℝ} (ha : 0<a) :
    ∃ M : ℝ, 0<M ∧ ∀ {s : ℝ}, a≤s → s≤2 → ∀ z∈Q 3, ∀ l, ‖packed (G (pt z s)) l‖≤M := by
  let K := Icc a 2 ×ˢ univ.pi (fun _ : Fin 3 => Icc (-3:ℝ) 3)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc))
  let f := fun (l : Fin 24) (u : ℝ×Space) => packMap l (G (pt u.2 u.1))
  have cd (l : Fin 24) : ContinuousOn (f l) K :=
    (packMap l).continuous.comp_continuousOn (hc.comp Input3SourceBand.continuous_pt.continuousOn (by
      intro z hz
      exact (Input3PhysicalKernel.pt_slab _ _).2 ⟨ha.trans_le hz.1.1,lt_of_le_of_lt hz.1.2 (by norm_num)⟩))
  choose D hD using fun l => hK.exists_bound_of_continuousOn (cd l)
  let M := 1+∑ l : Fin 24, |D l|
  refine ⟨M,by dsimp [M];positivity,?_⟩
  intro s has hs z hz l
  have h := hD l (s,z) ⟨⟨has,hs⟩,Q_subset 3 hz⟩
  have hd := Finset.single_le_sum (f:=fun l : Fin 24 => |D l|) (fun k _ => abs_nonneg (D k)) (Finset.mem_univ l)
  exact (show ‖packed (G (pt z s)) l‖≤D l by simpa only [f,packMap_apply] using h).trans (by dsimp [M];linarith [le_abs_self (D l)])

theorem source_small {Γ : Set Point} {G : Point→St} (hc : ContinuousOn G Slab) {e H : ℝ} (he : 0<e) (hH : 0<H)
    (hsep : ∀ p∈Γ, ∀ q∈Slab, dist q p<e → ∀ z∈Q0box 0, G z≠0 →
      e≤|q 3-z 3| ∨ ∃ j : Fin 3, H≤‖dj j (disp q z)‖) :
    ∀ p∈Γ, ∀ a : ℝ, 0<a → ∀ᶠ T : ℕ in atTop, ∀ q∈Slab, dist q p<e → a≤q 3 → q 3≤2 → ∀ l : Fin 24,
      ‖Input3MaskedJets.source (box T) (fun n => (window T n:ℂ)) G l q‖≤1 := by
  intro p hp a ha
  obtain ⟨M,hM,HM⟩ := compact_source hc ha
  let V := volume.real (Q 3)
  have hv : 0≤V := ENNReal.toReal_nonneg
  let A := (1+M*V)⁻¹
  have hA : 0<A := by dsimp [A];positivity
  filter_upwards [Input3RemoteFloor.jump_window hH A hA] with T hT q hq hqp has hs l
  rw [source_formula T hc l hq]
  apply (norm_setIntegral_le_of_norm_le_const (C:=A*M) Input3SmoothPeriodicTests.finite_cube ?_).trans
  · change A*M*V≤1
    rw [mul_assoc]
    exact (inv_mul_le_one₀ (by positivity : 0<1+M*V)).mpr (by linarith)
  · intro z hz
    let w := pt z (q 3)
    have hw : w∈Q0box 0 := ⟨by simpa [w,pt,KWMW268.a] using hz,by simpa only [w,pt_height] using hq⟩
    by_cases hzero : G w=0
    · change ‖_*packed (G w) l‖≤_
      rw [hzero,←packMap_apply,map_zero,mul_zero,norm_zero];positivity
    rcases hsep p hp q hq hqp w hw hzero with impossible|⟨j,hj⟩
    · simp only [w,pt_height,sub_self,abs_zero] at impossible;linarith
    have eq : disp q w=horizontal q-z := by ext k;simp [w,disp,pt,horizontal,Fin.snoc_castSucc]
    rw [eq] at hj
    rw [norm_mul]
    exact mul_le_mul (hT j _ hj) (HM has hs z hz l) (norm_nonneg _) hA.le

end Input3RemoteJump
