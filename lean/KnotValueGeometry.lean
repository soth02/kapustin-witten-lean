import KnotValueDefinitions
import KnotBarrierDomain

set_option autoImplicit false
noncomputable section
namespace KWKnotValueGeometry
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryBound KWKnotValue

theorem distance_square (d : Data) (j : Fin 2) (p : Point) :
    (distance d j p)^2 = (p 1-center d j)^2+(p 2)^2+(p 3)^2 :=
  Real.sq_sqrt (by positivity)

theorem planar_square (d : Data) (j : Fin 2) (p : Point) :
    (planarDistance d j (boundaryPoint p))^2 = (p 1-center d j)^2+(p 2)^2 :=
  Real.sq_sqrt (by positivity)

theorem distance_decomposition (d : Data) (j : Fin 2) (p : Point) :
    (distance d j p)^2 = (planarDistance d j (boundaryPoint p))^2+(p 3)^2 := by
  rw [distance_square,planar_square]

theorem root_distance_product (d : Data) (j : Fin 2) (p : Point) :
    distanceProduct d p = distance d j p*distance d (Fin.rev j) p := by
  fin_cases j <;> simp [distanceProduct,Fin.rev,mul_comm]

theorem radius_identity (d : Data) (j : Fin 2) (p : Point) :
    distance d j p = KWKnotBarrierDomain.radius (center d j) (p 1,p 2,p 3) := rfl

theorem other_factor_lower (d : Data) (ha : 0 < d.a) (j : Fin 2) (p : Point)
    (hR : distance d j p ≤ d.a/4) :
    d.a ≤ planarDistance d (Fin.rev j) (boundaryPoint p) := by
  have hjs := distance_square d j p
  have hjn : 0 ≤ distance d j p := Real.sqrt_nonneg _
  have hdx : |p 1-center d j| ≤ d.a/4 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (p 2),sq_nonneg (p 3)]
  have hos := planar_square d (Fin.rev j) p
  have hon : 0 ≤ planarDistance d (Fin.rev j) (boundaryPoint p) := Real.sqrt_nonneg _
  fin_cases j <;> simp [Fin.rev,center] at hdx hos hon ⊢ <;>
    rcases abs_le.mp hdx with ⟨hl,hu⟩ <;> nlinarith [sq_nonneg (p 2)]

theorem own_factor_le_radius (d : Data) (j : Fin 2) (p : Point) :
    planarDistance d j (boundaryPoint p) ≤ distance d j p := by
  have he := distance_decomposition d j p
  have hp : 0 ≤ planarDistance d j (boundaryPoint p) := Real.sqrt_nonneg _
  have hR : 0 ≤ distance d j p := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (p 3)]

theorem root_distance_near (d : Data) (ha : 0 < d.a) (j : Fin 2) (p : Point)
    (hR : distance d j p ≤ d.a/4) :
    rootDistance d (boundaryPoint p) = planarDistance d j (boundaryPoint p) := by
  have ho := other_factor_lower d ha j p hR
  have hj := own_factor_le_radius d j p
  have hle : planarDistance d j (boundaryPoint p) ≤ planarDistance d (Fin.rev j) (boundaryPoint p) := by linarith
  fin_cases j <;> simp [Fin.rev] at hle ⊢
  · exact min_eq_left hle
  · exact min_eq_right hle

theorem knot_window_geometry (d : Data) (ha : 0 < d.a) (j : Fin 2) (p : Point)
    (hy : 0 < p 3) (hR : distance d j p ≤ d.a/4) :
    0 < distance d j p ∧ p 3 ≤ distance d j p ∧
      d.a ≤ planarDistance d (Fin.rev j) (boundaryPoint p) ∧
      planarDistance d (Fin.rev j) (boundaryPoint p) ≤ distance d (Fin.rev j) p ∧
      distance d (Fin.rev j) p ≤ 2*planarDistance d (Fin.rev j) (boundaryPoint p) := by
  have hjs := distance_square d j p
  have hjn : 0 ≤ distance d j p := Real.sqrt_nonneg _
  have hyp : p 3 ≤ distance d j p := by nlinarith [sq_nonneg (p 1-center d j),sq_nonneg (p 2)]
  have hdx : |p 1-center d j| ≤ d.a/4 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (p 2),sq_nonneg (p 3)]
  have hos := planar_square d (Fin.rev j) p
  have hon : 0 ≤ planarDistance d (Fin.rev j) (boundaryPoint p) := Real.sqrt_nonneg _
  have hao : d.a ≤ planarDistance d (Fin.rev j) (boundaryPoint p) := by
    fin_cases j <;> simp [Fin.rev,center] at hdx hos hon ⊢ <;>
      rcases abs_le.mp hdx with ⟨hl,hu⟩ <;> nlinarith [sq_nonneg (p 2)]
  have hfs := distance_decomposition d (Fin.rev j) p
  have hfn : 0 ≤ distance d (Fin.rev j) p := Real.sqrt_nonneg _
  have hheight : p 3 ≤ planarDistance d (Fin.rev j) (boundaryPoint p) := by linarith
  refine ⟨hy.trans_le hyp,hyp,hao,?_,?_⟩
  · nlinarith [sq_nonneg (p 3)]
  · have hys : (p 3)^2 ≤ (planarDistance d (Fin.rev j) (boundaryPoint p))^2 := by nlinarith
    nlinarith

theorem reduced_remainder_identity (d : Data) (j : Fin 2) (p : Point)
    (hy : 0 < p 3) (hR : 0 < distance d j p)
    (ho : 0 < planarDistance d (Fin.rev j) (boundaryPoint p))
    (hRo : 0 < distance d (Fin.rev j) p) :
    reducedRemainder d j p =
      (U d p-Real.log (p 3*distanceProduct d p))+
        Real.log (distance d (Fin.rev j) p/planarDistance d (Fin.rev j) (boundaryPoint p)) := by
  rw [root_distance_product d j p,
    Real.log_mul hy.ne' (mul_pos hR hRo).ne',Real.log_mul hR.ne' hRo.ne',
    Real.log_div hRo.ne' ho.ne']
  unfold reducedRemainder
  rw [Real.log_mul hy.ne' hR.ne']
  ring

theorem reduced_coarse_bound (d : Data) (ha : 0 < d.a) (hS2 : S2 d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j : Fin 2, ∀ p : Point, 0 < p 3 →
      distance d j p ≤ d.a/4 → |reducedRemainder d j p| ≤ K := by
  obtain ⟨M,hM,hbound⟩ := hS2
  refine ⟨M+Real.log 2,add_nonneg hM (Real.log_nonneg (by norm_num)),?_⟩
  intro j p hy hR
  obtain ⟨hj,_,haq,hql,hqu⟩ := knot_window_geometry d ha j p hy hR
  have hq := ha.trans_le haq
  have hro := hq.trans_le hql
  have hlo : 1 ≤ distance d (Fin.rev j) p/planarDistance d (Fin.rev j) (boundaryPoint p) :=
    (le_div_iff₀ hq).mpr (by simpa using hql)
  have hhi : distance d (Fin.rev j) p/planarDistance d (Fin.rev j) (boundaryPoint p) ≤ 2 :=
    (div_le_iff₀ hq).mpr hqu
  have hlog : |Real.log (distance d (Fin.rev j) p/planarDistance d (Fin.rev j) (boundaryPoint p))|
      ≤ Real.log 2 := by
    rw [abs_of_nonneg (Real.log_nonneg hlo)]
    exact Real.log_le_log (div_pos hro hq) hhi
  rw [reduced_remainder_identity d j p hy hj hq hro]
  exact (abs_add _ _).trans (add_le_add (hbound p hy) hlog)

end KWKnotValueGeometry
