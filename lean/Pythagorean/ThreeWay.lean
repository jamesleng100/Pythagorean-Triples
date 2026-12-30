import Pythagorean.TripleRecovery

/-!
# Nonzero scalar coefficients give recovery in every direction
-/

noncomputable section

namespace Pythagorean.Recovery

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y z : V} {a b c : K}

theorem of_smul (W : Submodule K V) (ha : a ≠ 0) (hx : a • x ∈ W) : x ∈ W := by
  simpa only [inv_smul_smul₀ ha] using W.smul_mem a⁻¹ hx

theorem threeWay_of_relation (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (he : a • x + b • y + c • z = 0) : ThreeWay K x y z := by
  intro W
  refine ⟨?_,?_,?_⟩
  · intro hy hz
    apply of_smul W ha
    rw [add_assoc] at he
    rw [eq_neg_of_add_eq_zero_left he]
    exact W.neg_mem (W.add_mem (W.smul_mem b hy) (W.smul_mem c hz))
  · intro hx hz
    apply of_smul W hb
    rw [add_comm (a • x),add_assoc] at he
    rw [eq_neg_of_add_eq_zero_left he]
    exact W.neg_mem (W.add_mem (W.smul_mem a hx) (W.smul_mem c hz))
  · intro hx hy
    apply of_smul W hc
    rw [add_comm] at he
    rw [eq_neg_of_add_eq_zero_left he]
    exact W.neg_mem (W.add_mem (W.smul_mem a hx) (W.smul_mem b hy))

theorem ThreeWay.scale (h : ThreeWay K x y z) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ThreeWay K (a • x) (b • y) (c • z) := by
  intro W
  exact ⟨fun hy hz => W.smul_mem a ((h W).1 (of_smul W hb hy) (of_smul W hc hz)),
    fun hx hz => W.smul_mem b ((h W).2.1 (of_smul W ha hx) (of_smul W hc hz)),
    fun hx hy => W.smul_mem c ((h W).2.2 (of_smul W ha hx) (of_smul W hb hy))⟩

theorem ThreeWay.map (h : ThreeWay K x y z) {V' : Type} [AddCommGroup V'] [Module K V']
    (f : V →ₗ[K] V') : ThreeWay K (f x) (f y) (f z) :=
  fun W => h (W.comap f)

theorem ThreeWay.unscale (h : ThreeWay K (a • x) (b • y) (c • z))
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : ThreeWay K x y z := by
  simpa only [inv_smul_smul₀ ha,inv_smul_smul₀ hb,inv_smul_smul₀ hc] using
    h.scale (inv_ne_zero ha) (inv_ne_zero hb) (inv_ne_zero hc)

end Pythagorean.Recovery
