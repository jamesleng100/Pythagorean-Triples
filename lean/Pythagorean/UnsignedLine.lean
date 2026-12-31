import Pythagorean.AxisSystem
import Pythagorean.SignSpan

/-!
# Sign reversal from three independent directions

One axis can be symmetrized at a time. A separate projection of all
simultaneous choices of signs will not be needed.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter

variable {E G : Type} [Field E] [AddCommGroup G] {F : Subfield E} {r : ℕ}

theorem sign_from_three {Z : G → Set E} {a b c : G}
    (hs : ∀ u, (Z u).encard ≤ r)
    (h : ∀ u v, Z (u+v) ⊆ acl F (Z u ∪ Z v))
    (ha : (r:ℕ∞) ≤ (geom F).eRk (Z a))
    (hb : (r:ℕ∞) + r ≤ (geom F).eRk (Z b ∪ Z (a+b)))
    (hc : (r:ℕ∞) + r ≤ (geom F).eRk (Z c ∪ Z (a+c)))
    (ht : (r:ℕ∞) + r + r ≤ (geom F).eRk (Z a ∪ Z b ∪ Z c)) :
    Z (-a) ⊆ acl F (Z a) := by
  have hf (u) := finite_of_encard_le_coe (hs u)
  have hr (u) := ((geom F).eRk_le_encard _).trans (hs u)
  have he (u) : Z u ⊆ acl F (Z (-a) ∪ Z (a+u)) := by
    simpa only [neg_add_cancel_left] using h (-a) (a+u)
  exact recover_sign (hf a) (le_antisymm (hr _) ha) (hr b) (hr c) ht
    (sign_span (hf b) (hf _) (hr _) (hr _) hb (h a b) (he b))
    (sign_span (hf c) (hf _) (hr _) (hr _) hc (h a c) (he c))

structure UnsignedLine (F : Subfield E) (r : ℕ) (Z : Axis → Set E) : Prop where
  zero : Z 0 = ∅
  size : ∀ a, (Z a).encard ≤ r
  rank : ∀ {a}, a ≠ 0 → (r:ℕ∞) ≤ (geom F).eRk (Z a)
  pair : ∀ {a b}, Lin2 a b → (r:ℕ∞) + r ≤ (geom F).eRk (Z a ∪ Z b)
  triple : ∀ {a b c}, Lin3 a b c →
    (r:ℕ∞) + r + r ≤ (geom F).eRk (Z a ∪ Z b ∪ Z c)
  add : ∀ a b, Z (a+b) ⊆ acl F (Z a ∪ Z b)

def signedLine (Z : Axis → Set E) (a : Axis) := Z a ∪ Z (-a)

namespace UnsignedLine

variable {Z : Axis → Set E} (h : UnsignedLine F r Z)

include h

theorem sign (a : Axis) : Z (-a) ⊆ acl F (Z a) := by
  by_cases he : a = 0
  · simp [he,h.zero]
  obtain ⟨b,hb⟩ := (generic_pair he).exists
  obtain ⟨c,hc⟩ := hb.generic_triple.exists
  exact sign_from_three h.size h.add (h.rank he) (h.pair hb.add_left.symm)
    (h.pair hc.first_last.add_left.symm) (h.triple hc)

theorem sub (a b : Axis) : Z (a-b) ⊆ acl F (Z a ∪ Z b) := by
  rw [sub_eq_add_neg]
  exact (h.add _ _).trans (acl_trans
    (union_subset (subset_union_left.trans subset_acl) ((h.sign b).trans (acl_mono subset_union_right))))

theorem sym_span (a : Axis) : signedLine Z a ⊆ acl F (Z a) := union_subset subset_acl (h.sign a)

theorem sym_rank {a : Axis} (ha : a ≠ 0) : (geom F).eRk (signedLine Z a) = r :=
  le_antisymm ((rank_le_of_acl (h.sym_span a)).trans
    (((geom F).eRk_le_encard _).trans (h.size a)))
    ((h.rank ha).trans ((geom F).eRk_mono subset_union_left))

theorem multiple {a : Axis} {n : ℕ} (hn : 0 < n) : Z a ⊆ acl F (Z (n • a)) := by
  by_cases ha : a = 0
  · rw [ha,h.zero]
    exact empty_subset _
  apply reverse_span (finite_of_encard_le_coe (h.size _))
  · clear hn
    induction n with
    | zero => simp [h.zero]
    | succ n ih =>
      rw [succ_nsmul]
      exact (h.add _ _).trans (acl_trans (union_subset ih subset_acl))
  exact (((geom F).eRk_le_encard _).trans (h.size _)).trans
    (h.rank ((generic_pair ha).exists.choose_spec.mul_left hn).left)

end UnsignedLine

end Pythagorean.Faces

