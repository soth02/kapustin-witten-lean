import Input3LocalInterpolation
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWFmu370 Input3Period
open KWXprimeU1 (RhoD)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3Localization

theorem box_convex (k : ℕ) : Convex ℝ (Q0box k) := by
  intro x hx y hy a b ha hb hab
  have hc (i : Fin 4) (l h : ℝ) (xl : l<x i) (xh : x i<h) (yl : l<y i) (yh : y i<h) :
      (a • x+b • y) i∈Ioo l h :=
    (convex_Ioo l h) ⟨xl,xh⟩ ⟨yl,yh⟩ ha hb hab
  exact ⟨fun i => hc i.castSucc _ _ (hx.1 i).1 (hx.1 i).2 (hy.1 i).1 (hy.1 i).2,
    hc 3 _ _ hx.2.1 hx.2.2 hy.2.1 hy.2.2⟩

theorem unit_sum (v : Point) : (∑ i : Fin 4, v i • (Pi.single i 1:Point))=v := by
  ext j
  simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]

theorem axis_bound (D : Point →L[ℝ] St) {B : ℝ} (hB : 0≤B)
    (h : ∀ i : Fin 4, ‖D (Pi.single i 1)‖≤B) : ‖D‖ ≤ 4*B := by
  apply D.opNorm_le_bound (by positivity)
  intro v
  calc ‖D v‖=‖∑ i : Fin 4, v i • D (Pi.single i 1)‖ := by
          conv_lhs => rw [←unit_sum v,map_sum]
          simp only [map_smul]
    _ ≤ ∑ i : Fin 4, ‖v i • D (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, ‖v‖*B := Finset.sum_le_sum (fun i _ => by
          rw [norm_smul];exact mul_le_mul (norm_le_pi_norm v i) (h i) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp;ring

noncomputable def heightField (U : Point → St) (p : Point) : St := p 3 • U p

/-- The height multiplier turns the five degenerate coordinate estimates into an
ordinary Lipschitz bound all the way to the two height faces of the cell. -/
theorem height_lipschitz (k : ℕ) (x : X k) (p q : Point) (hp : p∈Q0box k) (hq : q∈Q0box k) :
    ‖heightField (Xchart k x) p-heightField (Xchart k x) q‖≤ 8*Nx k x*dist p q := by
  let U := Xchart k x
  let N := Nx k x
  obtain ⟨hN,H⟩ := Nx_dominates k x
  have hd : DifferentiableOn ℝ U (Q0box k) :=
    (((xRep_spec x).1.differentiableOn (by simp)).mono (fun _ hp => hp.2)).congr (xRep_spec x).2.2.1.symm
  have hf (z : Point) (hz : z∈Q0box k) :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) 3).hasFDerivAt.smul
      ((hd z hz).differentiableAt ((KWL0321.Q0box_open k).mem_nhds hz)).hasFDerivAt
  have hl (z : Point) (hz : z∈Q0box k) : ‖fderiv ℝ (heightField U) z‖ ≤ 8*N := by
    apply LE.le.trans (axis_bound _ (B:=2*N) (by dsimp [N];positivity) ?_) (by ring_nf;exact le_rfl)
    intro i
    rw [show fderiv ℝ (heightField U) z=_ from (hf z hz).fderiv]
    change ‖z 3 • fderiv ℝ U z (Pi.single i 1)+(Pi.single i 1:Point) 3 • U z‖≤2*N
    have hsingle : |(Pi.single i 1:Point) 3|≤1 := by
      by_cases h : i=3 <;> simp [Pi.single_apply,h]
    apply (norm_add_le ..).trans
    rw [norm_smul ((Pi.single i 1:Point) 3),Real.norm_eq_abs]
    have h1 := (H z hz).1
    have h2 := (H z hz).2 i
    apply (add_le_add h2 (mul_le_mul hsingle h1 (norm_nonneg _) zero_le_one)).trans_eq
    ring
  have hv := (box_convex k).norm_image_sub_le_of_norm_fderiv_le (f:=heightField U)
    (fun z hz => (hf z hz).differentiableAt) hl hq hp
  simpa only [dist_eq_norm] using hv

end Input3Localization
