import Log484
set_option autoImplicit false
open scoped Topology
open KWCoordinateLaplacian KWEnergyStepC3AK083N361
namespace KWKnotFrame484
 theorem radius_sq (c : ℝ) (q : Point) :
    (Rp c q)^2 = (q.1-c)^2+q.2.1^2+q.2.2^2 := by
  rw [KWEnergyStepC3PT392Bridge416.Rp_eq]
  exact Real.sq_sqrt (by unfold KWEnergyStepC3PT392Bridge416.Sq; positivity)
 theorem model_x_second (a c : ℝ) (ha : 0 < a) (q : Point) (hy : 0 < q.2.2) :
    deriv (deriv (xSlice (fun p => Real.log (2*a*p.2.2*Rp c p)) q)) q.1 =
      1/(Rp c q)^2 - 2*(q.1-c)^2/(Rp c q)^4 := by
  have he : xSlice (fun p => Real.log (2*a*p.2.2*Rp c p)) q =
      fun t => (Real.log (2*a)+Real.log q.2.2) + (1/2:ℝ)*Real.log ((t-c)^2+(q.2.1^2+q.2.2^2)) := by
    funext t
    rw [xSlice, model_split a c ha (t,q.2.1,q.2.2) hy]
    simp only [Prod.fst, Prod.snd]
    congr 2 <;> ring
  rw [he, profile_second _ _ _ _ (by positivity)]
  rw [show (Rp c q)^4 = ((Rp c q)^2)^2 by ring, radius_sq]
  ring
 theorem model_w_second (a c : ℝ) (ha : 0 < a) (q : Point) (hy : 0 < q.2.2) :
    deriv (deriv (wSlice (fun p => Real.log (2*a*p.2.2*Rp c p)) q)) q.2.1 =
      1/(Rp c q)^2 - 2*q.2.1^2/(Rp c q)^4 := by
  have he : wSlice (fun p => Real.log (2*a*p.2.2*Rp c p)) q =
      fun t => (Real.log (2*a)+Real.log q.2.2) + (1/2:ℝ)*Real.log ((t-0)^2+((q.1-c)^2+q.2.2^2)) := by
    funext t
    rw [wSlice, model_split a c ha (q.1,t,q.2.2) hy]
    simp only [Prod.fst, Prod.snd]
    congr 2 <;> ring
  rw [he, profile_second _ _ _ _ (by positivity)]
  rw [show (Rp c q)^4 = ((Rp c q)^2)^2 by ring, radius_sq]
  ring
 theorem model_y_second (a c : ℝ) (ha : 0 < a) (q : Point) (hy : 0 < q.2.2) :
    deriv (deriv (ySlice (fun p => Real.log (2*a*p.2.2*Rp c p)) q)) q.2.2 =
      -(1/q.2.2^2)+1/(Rp c q)^2 - 2*q.2.2^2/(Rp c q)^4 := by
  have he : ySlice (fun p => Real.log (2*a*p.2.2*Rp c p)) q =ᶠ[𝓝 q.2.2]
      fun t => Real.log (2*a)+Real.log t + (1/2:ℝ)*Real.log (t^2+((q.1-c)^2+q.2.1^2)) := by
    filter_upwards [show ∀ᶠ t in 𝓝 q.2.2, 0 < t from lt_mem_nhds hy] with t ht
    rw [ySlice, model_split a c ha (q.1,q.2.1,t) ht]
    simp only [Prod.fst, Prod.snd]
    congr 2 <;> ring
  rw [he.deriv.deriv_eq, vertical_second _ _ _ hy (by positivity)]
  rw [show (Rp c q)^4 = ((Rp c q)^2)^2 by ring, radius_sq]
  ring
 theorem model_laplacian (a c : ℝ) (ha : 0 < a) (q : Point) (hy : 0 < q.2.2) :
    laplacian (fun p => Real.log (2*a*p.2.2*Rp c p)) q = -(1/q.2.2^2)+1/(Rp c q)^2 := by
  unfold laplacian
  rw [model_x_second a c ha q hy, model_w_second a c ha q hy, model_y_second a c ha q hy]
  have hr : Rp c q ≠ 0 := (lt_of_lt_of_le hy (KWAssembly474.y_le_Rp474 c q hy)).ne'
  have hs := radius_sq c q
  calc
    _ = -(1/q.2.2^2) + 3/(Rp c q)^2 -
        2*((q.1-c)^2+q.2.1^2+q.2.2^2)/(Rp c q)^4 := by ring
    _ = -(1/q.2.2^2) + 1/(Rp c q)^2 := by
      rw [← hs]
      field_simp [hr, hy.ne'] <;> ring
end KWKnotFrame484
