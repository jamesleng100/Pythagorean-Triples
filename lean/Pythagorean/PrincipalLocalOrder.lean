import Pythagorean.PrincipalCyclicRow
import Pythagorean.PrincipalDescend

/-!
# Bounding the order of the local shift in the joint orbit group
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian Equiv
open scoped Classical

set_option maxHeartbeats 550000 in
theorem local_order {p : ℕ} [Fact p.Prime] {T : Scheme} (ht : T ∈ models (ZMod p))
    {X : Type} {μ : Mass X} {A : Set X} {ε : ℝ} {k b : ℕ}
    {e : X → Eight → ℕ} (he : 0 ≤ ε)
    (hd : Dispersed μ A (fun x i => (pairedTime (e x) i : ZMod (p^b))) ε)
    (ha : Fintype.card (Perm Four) * ε < μ A)
    {g : T.LabelsAt k} {y : Eight → T.LabelsAt k}
    (h : ∀ x ∈ A, augment g (e x) y ∈ (T.descend k).pass k) :
    g^(p^b) = 1 := by
  obtain ⟨q,hq⟩ := QuotientGroup.mk'_surjective (T.joint k) g
  change T.project k q = g at hq
  obtain ⟨u,rfl⟩ := T.represents k y
  rw [← hq,← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  have hh (x) (hx : x ∈ A) : augment q (e x) u ∈ T.pass k := by
    rw [← T.descend_pass k]
    have heq : T.labels k (augment q (e x) u) = augment g (e x) (T.labels k u) := by
      funext i
      simp only [Tree.labels,Function.comp_apply,augment,map_mul,map_pow,hq]
    rw [heq]
    exact h x hx
  obtain ⟨R,M,_,_,_,_,J,hJ,η,hη,c,v,rfl⟩ := ht
  exact cyclic_prefix (c := c) (v := v) (p := p) (q := q) (u := u) hJ hη k b (e := e) he hd ha hh

end Pythagorean.Principal

