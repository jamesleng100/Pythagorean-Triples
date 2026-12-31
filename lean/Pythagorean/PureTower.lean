import Pythagorean.FrobeniusCost

/-!
# Adjoining purely inseparable elements

We use ambient subfields so that the fixed field of parameters can change.
-/

noncomputable section

namespace Pythagorean.Faces

open Polynomial Set

variable {E : Type} [Field E] {L B : Subfield E} {p : ℕ} {S T : Set E} {x : E}

def Pure (p : ℕ) (L : Subfield E) (S : Set E) :=
  ∀ x ∈ S, ∃ n : ℕ, x^(p^n) ∈ L

theorem Pure.mono (h : Pure p L S) (hb : L ≤ B) : Pure p B S := by
  intro x hx
  obtain ⟨n,hn⟩ := h x hx
  exact ⟨n,hb hn⟩

theorem pure_inside (h : S ⊆ L) : Pure p L S :=
  fun _ hx => ⟨0,by simpa using h hx⟩

theorem Pure.union (hs : Pure p L S) (ht : Pure p L T) : Pure p L (S ∪ T) :=
  fun x hx => hx.elim (hs x) (ht x)

theorem Pure.trans (h : Pure p L S) (hl : Pure p B L) : Pure p B S := by
  intro x hx
  obtain ⟨n,hn⟩ := h x hx
  obtain ⟨m,hm⟩ := hl _ hn
  exact ⟨n+m,by rw [pow_add,pow_mul]; exact hm⟩

variable [Fact p.Prime] [CharP E p]

def pureHull (p : ℕ) [Fact p.Prime] [CharP E p] (L : Subfield E) : Subfield E where
  carrier := {x | ∃ n : ℕ, iterateFrobenius E p n x ∈ L}
  zero_mem' := ⟨0,by rw [map_zero]; exact L.zero_mem⟩
  one_mem' := ⟨0,by rw [map_one]; exact L.one_mem⟩
  neg_mem' := by
    rintro x ⟨n,h⟩
    exact ⟨n,by rw [map_neg]; exact L.neg_mem h⟩
  inv_mem' := by
    rintro x ⟨n,h⟩
    exact ⟨n,by rw [map_inv₀]; exact L.inv_mem h⟩
  add_mem' := by
    rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    refine ⟨n+m,?_⟩
    rw [map_add]
    apply L.add_mem
    · change x^(p^(n+m)) ∈ L
      rw [pow_add,pow_mul]
      exact _root_.pow_mem hx _
    change y^(p^(n+m)) ∈ L
    rw [add_comm,pow_add,pow_mul]
    exact _root_.pow_mem hy _
  mul_mem' := by
    rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    refine ⟨n+m,?_⟩
    rw [map_mul]
    apply L.mul_mem
    · change x^(p^(n+m)) ∈ L
      rw [pow_add,pow_mul]
      exact _root_.pow_mem hx _
    change y^(p^(n+m)) ∈ L
    rw [add_comm,pow_add,pow_mul]
    exact _root_.pow_mem hy _

theorem pure_hull (hb : Pure p L B) (hs : Pure p L S) : Pure p L (hull B S) := by
  have hh : B ≤ pureHull p L := fun _ h => hb _ h
  have ht : S ⊆ pureHull p L := fun _ h => hs _ h
  exact fun _ hx => hull_le hh ht hx

theorem minpoly_map_pure (hb : L ≤ B) (hp : Pure p L B) (hs : x ∈ sep L) :
    (minpoly L x).map (Subfield.inclusion hb) = minpoly B x := by
  let W := Subfield.extendScalars hb
  letI : IsPurelyInseparable L W := by
    apply (isPurelyInseparable_iff_pow_mem L p).mpr
    intro t
    obtain ⟨n,hn⟩ := hp _ t.property
    refine ⟨n,⟨_,hn⟩,?_⟩
    apply W.val.injective
    rw [map_pow]
    rfl
  exact minpoly.map_eq_of_isSeparable_of_isPurelyInseparable W x (mem_sep.mp hs)

theorem constants_pure (p : ℕ) [Fact p.Prime] [CharP E p] (B : Subfield E) :
    Pure p (sep B) (constants B) := by
  intro x hx
  have hi := (mem_constants.mp hx).isIntegral
  have hb : Bounded B x (minpoly B x).natDegree :=
    ⟨_,minpoly.ne_zero hi,le_rfl,minpoly.aeval B x⟩
  exact ⟨_,mem_sep.mpr (hb.frobenius p)⟩

end Pythagorean.Faces

