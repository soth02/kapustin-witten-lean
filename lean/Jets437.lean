import Defs437
set_option autoImplicit false
noncomputable section
namespace KWBarrier437
open scoped Topology
open Filter

def Jet (f : ℝ → ℝ) (x d e : ℝ) : Prop :=
 ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t) ∧ HasDerivAt g e x ∧ g x = d

theorem Jet.first {f : ℝ → ℝ} {x d e : ℝ} (h : Jet f x d e) : HasDerivAt f d x := by
 rcases h with ⟨g,hg,_,he⟩
 rw [← he]
 exact hg.self_of_nhds

theorem Jet.second {f : ℝ → ℝ} {x d e : ℝ} (h : Jet f x d e) : deriv (deriv f) x = e := by
 rcases h with ⟨g,hg,hd,_⟩
 have he : deriv f =ᶠ[𝓝 x] g := hg.mono (fun t ht => ht.deriv)
 rw [he.deriv_eq]
 exact hd.deriv

theorem jet_const (c x : ℝ) : Jet (fun _ => c) x 0 0 :=
 ⟨fun _ => 0, Eventually.of_forall (fun t => hasDerivAt_const t c), hasDerivAt_const x 0, rfl⟩

theorem jet_id (x : ℝ) : Jet (fun t => t) x 1 0 :=
 ⟨fun _ => 1, Eventually.of_forall hasDerivAt_id, hasDerivAt_const x 1, rfl⟩

theorem Jet.add {f g : ℝ → ℝ} {x a b c d : ℝ} (hf : Jet f x a b) (hg : Jet g x c d) :
 Jet (fun t => f t + g t) x (a+c) (b+d) := by
 rcases hf with ⟨f1,hf1,hf2,hfv⟩
 rcases hg with ⟨g1,hg1,hg2,hgv⟩
 refine ⟨fun t => f1 t + g1 t, ?_, hf2.add hg2, by simp only [hfv,hgv]⟩
 filter_upwards [hf1,hg1] with t ht hu
 exact ht.add hu

theorem Jet.mul {f g : ℝ → ℝ} {x a b c d : ℝ} (hf : Jet f x a b) (hg : Jet g x c d) :
 Jet (fun t => f t * g t) x (a*g x+f x*c) (b*g x+2*a*c+f x*d) := by
 have hf0 := hf.first
 have hg0 := hg.first
 rcases hf with ⟨f1,hf1,hf2,hfv⟩
 rcases hg with ⟨g1,hg1,hg2,hgv⟩
 refine ⟨fun t => f1 t*g t+f t*g1 t, ?_, ?_, by simp only [hfv,hgv]⟩
 · filter_upwards [hf1,hg1] with t ht hu
   exact ht.mul hu
 · convert (hf2.mul hg0).add (hf0.mul hg2) using 1
   rw [hfv,hgv]
   ring

theorem Jet.log {f : ℝ → ℝ} {x a b : ℝ} (hf : Jet f x a b) (hn : f x ≠ 0) :
 Jet (fun t => Real.log (f t)) x (a/f x) (b/f x-a^2/(f x)^2) := by
 have hf0 := hf.first
 have hne : ∀ᶠ t in 𝓝 x, f t ≠ 0 := hf0.continuousAt.eventually_ne hn
 rcases hf with ⟨f1,hf1,hf2,hfv⟩
 refine ⟨fun t => f1 t/f t, ?_, ?_, by simp only [hfv]⟩
 · filter_upwards [hf1,hne] with t ht hn
   exact ht.log hn
 · convert hf2.div hf0 hn using 1
   rw [hfv]
   field_simp
   <;> ring

theorem Jet.sqrt {f : ℝ → ℝ} {x a b : ℝ} (hf : Jet f x a b) (hp : 0 < f x) :
 Jet (fun t => Real.sqrt (f t)) x (a/(2*Real.sqrt (f x)))
 (b/(2*Real.sqrt (f x))-a^2/(4*(Real.sqrt (f x))^3)) := by
 have hf0 := hf.first
 have hne : ∀ᶠ t in 𝓝 x, f t ≠ 0 := hf0.continuousAt.eventually_ne hp.ne'
 have hs : Real.sqrt (f x) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
 rcases hf with ⟨f1,hf1,hf2,hfv⟩
 refine ⟨fun t => f1 t/(2*Real.sqrt (f t)), ?_, ?_, by simp only [hfv]⟩
 · filter_upwards [hf1,hne] with t ht hn
   exact ht.sqrt hn
 · convert hf2.div ((hf0.sqrt hp.ne').const_mul 2) (by positivity) using 1
   rw [hfv]
   field_simp
   <;> ring
end KWBarrier437
