import Pythagorean.LocalSplit

/-!
# Encoding two commuting rational actions by one rational action

There is a quotient map onto the product, with lifts of the individual
embeddings. This allows use of the one-group spectral representation.
-/

noncomputable section

namespace Pythagorean.Joint

theorem rational_surjection (A : Type) [CommGroup A] [Countable A] :
    ∃ r : D →* A, Function.Surjective r := by
  obtain ⟨b,hb⟩ := exists_surjective_nat A
  have hi : Set.Infinite {p : ℕ | p.Prime} := fun h => Nat.not_bddAbove_setOfPred_prime h.bddAbove
  letI : Infinite Nat.Primes := hi.to_subtype
  let e := Infinite.natEmbedding Nat.Primes
  let a (n : ℕ) := if h : n.Prime then b (Function.invFun e ⟨n,h⟩) else 1
  obtain ⟨r,hr⟩ := Residues.prime_hom a
  refine ⟨r,fun x => ?_⟩
  obtain ⟨n,rfl⟩ := hb x
  refine ⟨posNat (e n).val,?_⟩
  rw [hr _ (e n).property]
  unfold a
  rw [dif_pos (e n).property]
  exact congrArg b (Function.leftInverse_invFun e.injective n)

theorem encoding :
    ∃ (r : D →* D × D) (a b : D →* D), (∀ q, r (a q) = (q,1)) ∧ (∀ q, r (b q) = (1,q)) := by
  obtain ⟨r,hr⟩ := rational_surjection (D × D)
  obtain ⟨a,ha⟩ := lift_rationals r hr ((MonoidHom.id D).prod (1 : D →* D))
  obtain ⟨b,hb⟩ := lift_rationals r hr ((1 : D →* D).prod (MonoidHom.id D))
  exact ⟨r,a,b,ha,hb⟩

theorem paired_lift {G : Type} [CommGroup G] (η : D →* G) :
    ∃ (ρ : D →* G × G) (a b : D →* D),
      (∀ q, ρ (a q) = (η q,1)) ∧ (∀ q, ρ (b q) = (1,η q)) := by
  obtain ⟨r,a,b,ha,hb⟩ := encoding
  let f : D × D →* G × G := {
    toFun x := (η x.1,η x.2)
    map_one' := Prod.ext (map_one η) (map_one η)
    map_mul' _ _ := Prod.ext (map_mul η _ _) (map_mul η _ _)
  }
  refine ⟨f.comp r,a,b,fun q => ?_,fun q => ?_⟩
  · rw [MonoidHom.comp_apply,ha]
    exact Prod.ext rfl (map_one η)
  rw [MonoidHom.comp_apply,hb]
  exact Prod.ext (map_one η) rfl

end Pythagorean.Joint

