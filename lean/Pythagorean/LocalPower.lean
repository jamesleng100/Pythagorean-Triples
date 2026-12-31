import Pythagorean.ChooseBranch
import Pythagorean.LocalSlope
import Pythagorean.SquareWeight

/-!
# The local power law over the complex numbers
-/

noncomputable section

namespace Pythagorean.Local

open Set Labels Filter Commuting
open scoped Topology

variable {f g : D → ℂˣ}

theorem branch_log (hd : FiniteDefect g) (h : Tendsto (fun q => (g q:ℂ)) near (𝓝 1)) :
    ∃ (d : ℕ) (δ : ℝ), 0 < d ∧ BoundedLog d δ (fun q => Complex.log (g q)) := by
  obtain ⟨A,hA,he⟩ := law_at_one hd h
  have hl := h.clog (by simp : (1:ℂ) ∈ Complex.slitPlane)
  rw [Complex.log_one] at hl
  have hb : ∀ᶠ q in near, q ∈ A ∧ ‖Complex.log (g q)‖ < 1 := by
    filter_upwards [hA,hl.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))] with q hq hq'
    exact ⟨hq,hq'⟩
  obtain ⟨d,hd,δ,hδ,hh⟩ := eventually_near.mp hb
  refine ⟨d,δ,hd,hδ,?_,1,fun q hq => (hh q hq).2.le⟩
  intro q hq r hr hs
  have hq' := (hh q hq).2
  have hr' := (hh r hr).2
  have hu := (Complex.abs_im_le_norm _).trans_lt
    ((norm_add_le _ _).trans_lt (add_lt_add hq' hr'))
  have hv := abs_lt.mp hu
  rw [he _ (hh _ hq).1 _ (hh _ hr).1 (hh _ hs).1,Units.val_mul]
  have hz := Complex.log_exp (x := Complex.log (g q) + Complex.log (g r))
    (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  rwa [Complex.exp_add,Complex.exp_log (g q).ne_zero,Complex.exp_log (g r).ne_zero] at hz

def power (γ : ℂ) : D →* ℂˣ where
  toFun q := Units.mk0 (Complex.exp (γ * arch q)) (Complex.exp_ne_zero _)
  map_one' := by apply Units.ext; simp
  map_mul' q r := by
    apply Units.ext
    change Complex.exp (γ * arch (q*r)) = Complex.exp (γ * arch q) * Complex.exp (γ * arch r)
    rw [arch_mul,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem power_val (γ : ℂ) (q : D) :
    (power γ q:ℂ) = Complex.exp (γ * arch q) := rfl

theorem power_zero : power 0 = 1 := by
  ext q
  simp [power_val]

theorem power_two : power 2 = scalar ℂ square := by
  refine MonoidHom.ext fun q => Units.ext ?_
  rw [power_val,two_mul,Complex.exp_add,arch,← Complex.ofReal_exp,Real.exp_log (real_pos q)]
  change (((q.val:ℝ):ℂ)) * ((q.val:ℝ):ℂ) = algebraMap ℚ ℂ (q.val ^ 2)
  simp [pow_two]

def PowerForm (f : D → ℂˣ) (γ : ℂ) :=
  ∃ B : Set ℂˣ, B.Finite ∧ ∀ᶠ q in near, f q / power γ q ∈ B

theorem Limits.power_form (hl : Limits f) (hf : FiniteDefect f) : ∃ γ, PowerForm f γ := by
  obtain ⟨g,hfg,hg⟩ := hl.normalize
  obtain ⟨d,δ,hd,h⟩ := branch_log (hfg.defect hf) hg
  obtain ⟨γ,ε,hε,_,hh⟩ := h.linear
  obtain ⟨B,hB⟩ := hfg
  refine ⟨γ,B,B.finite_toSet,?_⟩
  filter_upwards [cell_mem hd hε] with q hq
  obtain ⟨b,hb,he⟩ := hB q
  have hy : g q = power γ q := by
    apply Units.ext
    change (g q:ℂ) = Complex.exp (γ * arch q)
    rw [← hh q hq,Complex.exp_log (g q).ne_zero]
  rw [he,hy,mul_div_cancel_right]
  exact hb

end Pythagorean.Local

