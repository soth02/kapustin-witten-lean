import Main689
set_option autoImplicit false
open KWCoordinateLaplacian KWScalarEnd124 KWHBarGJ689
open scoped Topology
namespace KWHBarGR693

theorem g_local_jets (a C x w y : ℝ) (hr : 0 < rad x w y) :
    ∀ᶠ t in 𝓝 x,
      HasDerivAt (fun s => C / rad s w y - 3*a^2 / rad s w y ^ 2)
        (-C*t / rad t w y ^ 3 + 6*a^2*t / rad t w y ^ 4) t := by
  have hp : ∀ᶠ t in 𝓝 x, 0 < rad t w y :=
    (rad_deriv x w y hr).continuousAt.eventually (Ioi_mem_nhds hr)
  exact hp.mono (fun t ht => (l1a_gj a C t w y ht).1)

theorem g_deriv_eq_near (a C x w y : ℝ) (hr : 0 < rad x w y) :
    deriv (fun s => C / rad s w y - 3*a^2 / rad s w y ^ 2) =ᶠ[𝓝 x]
      (fun t => -C*t / rad t w y ^ 3 + 6*a^2*t / rad t w y ^ 4) := by
  exact (g_local_jets a C x w y hr).mono (fun t ht => ht.deriv)

theorem g_sliceRegular1 (a C x w y : ℝ) (hr : 0 < rad x w y) :
    SliceRegular1 (fun t => C / rad t w y - 3*a^2 / rad t w y ^ 2) x := by
  have hg := (l1a_gj a C x w y hr).2.congr_of_eventuallyEq
    (g_deriv_eq_near a C x w y hr)
  refine sliceRegular1_of_jets _ (deriv _) x _ ?_ hg
  exact (g_local_jets a C x w y hr).mono
    (fun t ht => ht.differentiableAt.hasDerivAt)

theorem l1a_gr : ∀ (a C : ℝ) (p : Point), 0 < rad p.1 p.2.1 p.2.2 →
  SliceRegular (fun q : Point =>
    C / rad q.1 q.2.1 q.2.2 - 3*a^2 / rad q.1 q.2.1 q.2.2 ^ 2) p := by
  intro a C p hr
  change SliceRegular1 (fun t => C / rad t p.2.1 p.2.2 - 3*a^2 / rad t p.2.1 p.2.2 ^ 2) p.1 ∧
    SliceRegular1 (fun t => C / rad p.1 t p.2.2 - 3*a^2 / rad p.1 t p.2.2 ^ 2) p.2.1 ∧
    SliceRegular1 (fun t => C / rad p.1 p.2.1 t - 3*a^2 / rad p.1 p.2.1 t ^ 2) p.2.2
  refine ⟨g_sliceRegular1 a C p.1 p.2.1 p.2.2 hr, ?_, ?_⟩
  · have hs : (fun t => C / rad p.1 t p.2.2 - 3*a^2 / rad p.1 t p.2.2 ^ 2) =
        (fun t => C / rad t p.1 p.2.2 - 3*a^2 / rad t p.1 p.2.2 ^ 2) := by
      funext t
      rw [rad_swap_xw p.1 t p.2.2]
    rw [hs]
    exact g_sliceRegular1 a C p.2.1 p.1 p.2.2 (by rwa [← rad_swap_xw])
  · have hs : (fun t => C / rad p.1 p.2.1 t - 3*a^2 / rad p.1 p.2.1 t ^ 2) =
        (fun t => C / rad t p.2.1 p.1 - 3*a^2 / rad t p.2.1 p.1 ^ 2) := by
      funext t
      rw [rad_swap_xy p.1 p.2.1 t]
    rw [hs]
    exact g_sliceRegular1 a C p.2.2 p.2.1 p.1 (by rwa [← rad_swap_xy])

end KWHBarGR693
#check KWHBarGR693.l1a_gr
#print axioms KWHBarGR693.l1a_gr
