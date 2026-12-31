import Pythagorean.PrincipalPairs
import Pythagorean.EffectiveGenuine

/-!
# A tree of affine constraints for the equation on eight forms
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian Commuting Finset

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} {k : ℕ} {η : D →* Rˣ} {c : Four → Rˣ} {v : Four → M}
    {x y z : Eight → D}

theorem pair_quotient (x y z : Eight → D) (i : Four) :
    pair (x / y * z) i = pair x i / pair y i * pair z i := by
  simp only [pair,Pi.mul_apply,Pi.div_apply]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

theorem row_affine (h : ∀ q, (η q:R)-1 ∈ J)
    (hx : row η c v x ∈ layer M J (k+1)) (hy : row η c v y ∈ layer M J (k+1))
    (hz : row η c v z ∈ layer M J (k+1))
    (hs : ∀ j : Eight, Same (stabilizes η (v j.1) (layer M J k)) (z j) (y j)) :
    row η c v (x / y * z) ∈ layer M J (k+1) := by
  let W := layer M J (k+1)
  have he : row η c v (x / y * z) - (row η c v x - row η c v y + row η c v z) ∈ W := by
    simp only [row,← sum_sub_distrib,← sum_add_distrib]
    refine W.sum_mem fun i _ => ?_
    have hp : Same (stabilizes η (v i) (layer M J k)) (pair z i) (pair y i) :=
      same_product (hs (i,false)) (hs (i,true))
    simp only [term,pair_quotient,← smul_sub,← smul_add]
    exact W.smul_mem _ (orbit_affine h _ hp _)
  simpa only [sub_add_cancel] using W.add_mem he (W.add_mem (W.sub_mem hx hy) hz)

def tree (J : Ideal R) (η : D →* Rˣ) (h : ∀ q, (η q:R)-1 ∈ J)
    (c : Four → Rˣ) (v : Four → M) : Tree Eight D where
  prefixAt k j := stabilizes η (v j.1) (layer M J k)
  pass k := {x | row η c v x ∈ layer M J k}
  start j := by
    rw [layer_zero]
    apply top_unique
    intro q _
    change orbit η (v j.1) q - v j.1 ∈ (⊤ : Submodule R M)
    simp
  smaller j := by
    intro k l hkl q hx
    exact (layer_anti (M := M) (J := J) hkl) (show orbit η (v j.1) q - v j.1 ∈ layer M J l from hx)
  down := by
    intro k l hkl x hx
    exact (layer_anti (M := M) (J := J) hkl) (show row η c v x ∈ layer M J l from hx)
  stable k x y := row_stable (η := η) (c := c) (v := v) (x := x) (y := y) (W := layer M J k)
  forced k x y := row_forced (η := η) (c := c) (v := v) (x := x) (y := y) (W := layer M J k)
  affine k x y z hx hy hz _ hs :=
    row_affine (c := c) (v := v) (x := x) (y := y) (z := z) (k := k) h hx hy hz hs

theorem tree_end (hj : J ^ k = ⊥) (h : ∀ q, (η q:R)-1 ∈ J) :
    x ∈ (tree J η h c v).pass k ↔ row η c v x = 0 := by
  change row η c v x ∈ layer M J k ↔ _
  rw [layer_end hj,Submodule.mem_bot]

theorem tree_final_prefix (hj : J ^ k = ⊥) (h : ∀ q, (η q:R)-1 ∈ J)
    (hv : ∀ i, Faithful R (v i)) (j : Eight) (a b : D) :
    Same ((tree J η h c v).prefixAt k j) a b ↔ η a = η b := by
  change Same (stabilizes η (v j.1) (layer M J k)) a b ↔ _
  rw [stabilizes_iff,layer_end hj,Submodule.mem_bot,orbit,orbit,← sub_smul]
  exact ⟨fun he => Units.ext (sub_eq_zero.mp (hv _ _ he)),fun he => by rw [he,sub_self,zero_smul]⟩

end Pythagorean.Principal

