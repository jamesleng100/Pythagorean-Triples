import Pythagorean.SignalTwist
import Pythagorean.AngleBound

/-!
# Lifting the limiting scalar character

Covering space uniqueness forces the continuous lift to be additive.
It is then real linear, including the case of the constant character.
-/

noncomputable section

namespace Pythagorean.Drift

open Local Concentration

theorem exponential (f : ℝ → Circle) (hf : Continuous f) (h₀ : f 0 = 1)
    (ha : ∀ x y, f (x+y) = f x * f y) : ∃ t : ℝ, ∀ x, f x = Circle.exp (t*x) := by
  let F : C(ℝ,Circle) := ⟨f,hf⟩
  obtain ⟨g,⟨hg,hg'⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    F 0 0 (Circle.exp_zero.trans h₀.symm)
  have he (x : ℝ) : Circle.exp (g x) = f x := congrFun hg' x
  have hadd (x y : ℝ) : g (x+y) = g x + g y := by
    have hh : (fun t : ℝ => g (x+t)) = (fun t : ℝ => g x + g t) := by
      refine Circle.isCoveringMap_exp.eq_of_comp_eq
        (g.continuous.comp (continuous_const.add continuous_id))
        (continuous_const.add g.continuous) ?_ 0 ?_
      · funext t
        simp only [Function.comp_apply,Circle.exp_add,he,ha]
      simp only [add_zero,hg]
    exact congrFun hh y
  let H : ℝ →+ ℝ := { toFun := g, map_zero' := hg, map_add' := hadd }
  refine ⟨g 1,fun x => ?_⟩
  have hlinear : g x = g 1 * x := by
    have ht := map_real_smul H (show Continuous H from g.continuous) x 1
    rw [smul_eq_mul,smul_eq_mul,mul_one,mul_comm x] at ht
    exact ht
  rw [← hlinear,he]

abbrev Phase := D →* Circle

def power (t : ℝ) : Phase where
  toFun q := Circle.exp (t * arch q)
  map_one' := by simp
  map_mul' q r := by rw [arch_mul,mul_add,Circle.exp_add]

theorem power_apply (t : ℝ) (q : D) : power t q = Circle.exp (t * arch q) := rfl

theorem power_nat (t : ℝ) {p : ℕ} (hp : 0 < p) :
    (power t (posNat p) : ℂ) = wave (t * Real.log p) := by
  rw [power_apply,arch,posNat_val hp,Rat.cast_natCast]
  rfl

theorem power_add (t s : ℝ) : power (t+s) = power t * power s := by
  apply MonoidHom.ext
  intro q
  rw [MonoidHom.mul_apply,power_apply,power_apply,power_apply,add_mul,Circle.exp_add]

@[simp] theorem power_zero : power 0 = 1 := by
  ext q
  simp [power_apply]

variable {ι : Type}

theorem parameter (d : Signal.Data ι) (h : d.value 0 ≠ 0) :
    ∃ t : ℝ, d.archPhase h = power t ∧
      ∀ x : ℝ, d.value x = wave (t*x) * d.value 0 := by
  let f := fun x : ℝ => (⟨d.value x / d.value 0,by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div,d.norm_value,div_self (norm_ne_zero_iff.mpr h)]⟩ : Circle)
  have hf : Continuous f := Continuous.subtype_mk (d.continuous.div_const _) _
  have h₀ : f 0 = 1 := Subtype.ext (div_self h)
  have ha (x y : ℝ) : f (x+y) = f x * f y := by
    apply Subtype.ext
    change d.value (x+y) / d.value 0 = d.value x / d.value 0 * (d.value y / d.value 0)
    rw [div_mul_div_comm,← d.product_eq h,mul_div_mul_right _ _ h]
  obtain ⟨t,ht⟩ := exponential f hf h₀ ha
  refine ⟨t,MonoidHom.ext (fun q => ht (arch q)),fun x => ?_⟩
  exact (div_eq_iff h).mp (congrArg (fun z : Circle => (z:ℂ)) (ht x))

end Pythagorean.Drift

