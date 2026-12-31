import Pythagorean.FourFlags
import Pythagorean.RankReversal

/-!
# Algebraic closure on two axes

The zero row and column are understood as empty sets.
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {A B K : Type} [AddCommGroup A] [AddCommGroup B] [Field K]

structure Pairs (A B : Type) [AddCommGroup A] [AddCommGroup B] (F : Subfield K) where
  Z : A → B → Set K
  zeroL : ∀ b, Z 0 b = ∅
  zeroR : ∀ a, Z a 0 = ∅
  subL : ∀ a u b, Z (a-u) b ⊆ acl F (Z a b ∪ Z u b)
  subR : ∀ a b v, Z a (b-v) ⊆ acl F (Z a b ∪ Z a v)
  multR : ∀ a b (m : ℕ), 0 < m → Z a b ⊆ acl F (Z a (m • b))

namespace Pairs

variable {F : Subfield K} (P : Pairs A B F)

def known (S : Set K) : Flags A B where
  holds a b := P.Z a b ⊆ acl F S
  zeroL b := (P.zeroL b).subset.trans (empty_subset _)
  zeroR a := (P.zeroR a).subset.trans (empty_subset _)
  subL := fun h h' => (P.subL _ _ _).trans (acl_trans (union_subset h h'))
  subR := fun h h' => (P.subR _ _ _).trans (acl_trans (union_subset h h'))

def marked (a u c : A) (b v w : B) :=
  P.Z a v ∪ P.Z a w ∪ P.Z u b ∪ P.Z u w ∪ P.Z c b ∪ P.Z c v ∪
    P.Z (a+u) (b-v) ∪ P.Z (a+c) (b-w)

def grid (a u c : A) (b v w : B) :=
  P.Z a b ∪ P.Z a v ∪ P.Z a w ∪ P.Z u b ∪ P.Z u v ∪ P.Z u w ∪
    P.Z c b ∪ P.Z c v ∪ P.Z c w

def auxiliary (a s : A) (b t : B) (n : ℕ) :=
  P.Z (n • a - s) b ∪ P.Z s (b+t) ∪ P.Z (a+s) t ∪ P.Z a (n • b-t)

theorem marks {a u c : A} {b v w : B} {S : Set K}
    (h : P.marked a u c b v w ⊆ S) : (P.known S).Seeds a u c b v w := by
  simp only [marked,union_subset_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩,hh⟩ := h
  exact ⟨ha.trans subset_acl,hb.trans subset_acl,hc.trans subset_acl,hd.trans subset_acl,
    he.trans subset_acl,hf.trans subset_acl,hg.trans subset_acl,hh.trans subset_acl⟩

theorem grid_over_marked (a u c : A) (b v w : B) :
    P.grid a u c b v w ⊆ acl F (P.Z a b ∪ P.marked a u c b v w) := by
  let R := P.known (P.Z a b ∪ P.marked a u c b v w)
  have h : R.Seeds a u c b v w := P.marks subset_union_right
  have h₁ : R.holds a b := subset_union_left.trans subset_acl
  exact union_subset (union_subset (union_subset (union_subset (union_subset
    (union_subset (union_subset (union_subset h₁ h.av) h.aw) h.ub)
      (R.recover_diagonal h₁ h.ub h.av h.unit)) h.uw) h.cb) h.cv)
    (R.recover_diagonal h₁ h.cb h.aw h.diagonal)

theorem four_over_marked (a s c : A) (b t w : B) (n : ℕ) (hn : 0 < n) :
    P.auxiliary a s b t n ⊆
      acl F (P.marked a (s-n • a) c ((n*(n+1)) • b) (n • b-t) w) := by
  let R := P.known (P.marked a (s-n • a) c ((n*(n+1)) • b) (n • b-t) w)
  have h : R.Seeds a (s-n • a) c ((n*(n+1)) • b) (n • b-t) w := P.marks Subset.rfl
  obtain ⟨h₁,h₂,h₃,h₄⟩ := R.four n hn
    (fun {_ _ m} hm he => (P.multR _ _ m hm).trans (acl_trans he)) h
  exact union_subset (union_subset (union_subset h₁ h₂) h₃) h₄

end Pairs

end Pythagorean.Faces

