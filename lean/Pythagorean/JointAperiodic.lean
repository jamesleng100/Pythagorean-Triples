import Pythagorean.JointEdge
import Pythagorean.JointProduct

/-!
# Joint character cancellation on a fixed grid if either character is aperiodic
-/

noncomputable section

namespace Pythagorean

open Gaussian Cube Sieve Filter Finset
open scoped Classical Topology

namespace Joint

variable {p q : ℕ} (t : Turn p) (u : Turn q) {χ ψ : D →* Circle} (g : Grid)

def first : Eight := ((false,false),false)

theorem first_cancel (hs : Structure) (hne : p ≠ q) (hχ : ¬ Pretends χ) :
    Tendsto (fun N => fullSum t u χ ψ g N / (scale N:ℂ)) atTop (𝓝 0) := by
  have hL := independent t u hne
  have ho := oblique_forms t u
  letI : NeZero g.Q := ⟨g.pos.ne'⟩
  have h₁ : ∀ᶠ N in atTop, hi g N ≤ 2*N ∧ N+1 ≤ 2*g.size*hi g N := by
    filter_upwards [eventually_ge_atTop g.size] with N hN
    obtain ⟨ha,hb,hc⟩ := edges g hN
    exact ⟨by omega,hc.trans (Nat.mul_le_mul_left _ ha)⟩
  have h₂ : ∀ᶠ N in atTop, lo g N ≤ 2*N ∧ N+1 ≤ 2*g.size*lo g N := by
    filter_upwards [eventually_ge_atTop g.size] with N hN
    obtain ⟨ha,hb,hc⟩ := edges g hN
    exact ⟨by omega,hc⟩
  let f := weight χ ψ g
  have h := (edge_cancel hs hL ho hχ g.Q (hi g) h₁ f (weight_bound χ ψ g) first).sub
    (edge_cancel hs hL ho hχ g.Q (lo g) h₂ f (weight_bound χ ψ g) first)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop g.size] with N hn
  rw [← sub_div,edge,edge,fullSum,← sum_sub_distrib]
  apply congrArg (· / (scale N:ℂ))
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_prod_erase _ (fun j => weight χ ψ g N j (dot (forms t u j) z)) (mem_univ first),
    ← sub_mul]
  have he (x) : weight χ ψ g N first x = clip (2*N) χ x * mask g N false x := rfl
  rw [he,mask_clip g χ hn]
  split <;> simp [f]

theorem second_cancel (hs : Structure) (hne : p ≠ q) (hψ : ¬ Pretends ψ) :
    Tendsto (fun N => fullSum t u χ ψ g N / (scale N:ℂ)) atTop (𝓝 0) := by
  have hL := independent t u hne
  have ht (j : Eight) (hj : j ∈ univ.erase designated) :
      det (forms t u designated) (forms t u j) ≠ 0 :=
    hL _ _ (Ne.symm (mem_erase.mp hj).1)
  have hh := hs.variable_clip (oblique_forms t u designated) ht ψ hψ (fun N => 2*N)
    (B := 1) (by filter_upwards [eventually_ge_atTop 1] with N hn; exact ⟨le_rfl,by omega⟩)
    (weight χ ψ g) (fun n j _ => weight_bound χ ψ g n j)
  refine hh.congr' (Eventually.of_forall fun N => ?_)
  dsimp only
  rw [clipped,fullSum]
  apply congrArg (· / (scale N:ℂ))
  refine sum_congr rfl fun z _ => ?_
  exact mul_prod_erase _ (fun j => weight χ ψ g N j (dot (forms t u j) z)) (mem_univ designated)

end Joint

theorem Cube.Structure.joint_aperiodic (hs : Structure) {χ ψ : D →* Circle}
    (ha : ¬ Pretends χ ∨ ¬ Pretends ψ) (g : Grid) :
    Tendsto (fun n => cmean fun x : Grid.Square n => Joint.test χ ψ (g.shape x))
      atTop (𝓝 0) := by
  have hd : Decorrelation (envelope g (Joint.test χ ψ)) := by
    intro p q t u hne
    have hh : Tendsto (fun N => Joint.fullSum t u χ ψ g N / (scale N:ℂ)) atTop (𝓝 0) :=
      ha.elim (Joint.first_cancel t u g hs hne) (Joint.second_cancel t u g hs hne)
    have ht := hh.const_mul (Joint.constant χ ψ p q)
    rw [mul_zero] at ht
    have hr := (Complex.continuous_re.tendsto _).comp ht
    rw [Complex.zero_re] at hr
    refine hr.congr' ?_
    filter_upwards [eventually_ge_atTop g.size] with N hn
    exact (Joint.mixed_eq t u χ ψ hn).symm
  exact grid_cancel g (Joint.test χ ψ) (katai (envelope_support _ _)
    (envelope_bound _ _ (fun a => by simp [Joint.test,norm_mul,Circle.norm_coe])) hd)

end Pythagorean

