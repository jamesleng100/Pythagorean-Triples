import Pythagorean.AxisClosure
import Pythagorean.DegreeDescent
import Pythagorean.FlagIndependence
import Pythagorean.GenericPlane

/-!
# Removing the four flags that transfer a dilation between two axes

The rank argument is used on each individual layer. The four algebraic
operations will also work when the lattice directions and the integer
multiplier vary on the layers.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter

namespace Flags

variable {G : Type} [AddCommGroup G] {R : Flags G G} {a b s t u v : G}

theorem transfer_left (h₁ : R.holds (u-s) b) (h₂ : R.holds s (b+t))
    (h₃ : R.holds (a+s) t) (h₄ : R.holds a (v-t)) (h : R.holds a v) : R.holds u b := by
  have ht := R.subR h h₄
  rw [sub_sub_cancel] at ht
  have hs := R.subL h₃ ht
  rw [add_sub_cancel_left] at hs
  have hb := R.subR h₂ hs
  rw [add_sub_cancel_right] at hb
  simpa only [sub_add_cancel] using R.addL h₁ hb

theorem transfer_right (h₁ : R.holds (u-s) b) (h₂ : R.holds s (b+t))
    (h₃ : R.holds (a+s) t) (h₄ : R.holds a (v-t)) (h : R.holds u b) : R.holds a v := by
  have hs := R.subL h h₁
  rw [sub_sub_cancel] at hs
  have ht := R.subR h₂ hs
  rw [add_sub_cancel_left] at ht
  have ha := R.subL h₃ ht
  rw [add_sub_cancel_right] at ha
  simpa only [sub_add_cancel] using R.addR h₄ ha

end Flags

namespace Pairs

variable {E : Type} [Field E] {F : Subfield E} {r : ℕ}

structure Full (D : Pairs Axis Axis F) (r : ℕ) : Prop where
  finite : ∀ a b, (D.Z a b).Finite
  bound : ∀ a b, (geom F).eRk (D.Z a b) ≤ r
  grid_rank : ∀ {a u c b v w}, Lin3 a u c → Lin3 b v w →
    ↑(9*r) ≤ (geom F).eRk (D.grid a u c b v w)

variable {D : Pairs Axis Axis F}

theorem Full.auxiliary_fields [IsAlgClosed F] (h : D.Full r) {a b : Axis} {n : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hn : 0 < n) :
    ∃ (s t : Axis) (A H : Subfield E), Projects A H F ∧ F ≤ A ∧
      D.Z (n • a) b ⊆ A ∧ D.Z a (n • b) ⊆ A ∧ D.auxiliary a s b t n ⊆ H := by
  obtain ⟨u,hu⟩ := (generic_pair ha).exists
  obtain ⟨c,hc⟩ := hu.generic_triple.exists
  obtain ⟨v,hv⟩ := (generic_pair hb).exists
  obtain ⟨w,hw⟩ := (hv.mul_left (show 0 < n*(n+1) by positivity)).generic_triple.exists
  let s := u+n • a
  let t := n • b-v
  let Y := D.auxiliary a s b t n
  have hr : (geom F).eRk Y + r ≤ (geom F).eRk (D.Z a b ∪ Y) := by
    apply D.auxiliary_independent h.bound a s c b t w n hn
    rw [show s-n • a = u by simp [s],show n • b-t = v by simp [t]]
    exact h.grid_rank hc hw
  have hy : Y.Finite := (((h.finite _ _).union (h.finite _ _)).union
    (h.finite _ _)).union (h.finite _ _)
  have he : (geom F).eRk (D.Z a b) + (geom F).eRk Y ≤ (geom F).eRk (D.Z a b ∪ Y) := by
    rw [add_comm]
    exact (add_le_add le_rfl (h.bound _ _)).trans hr
  have hd := closure_disjoint (h.finite _ _) hy he
  refine ⟨s,t,(closureOver F (D.Z a b)).toSubfield,(closureOver F Y).toSubfield,
    fun _ hx => projection hd (fun a => a.property) hx,base_closure _ _,?_,?_,closure_subset⟩
  · have h₁ := (D.known (D.Z a b)).multipleL
      (show (D.known (D.Z a b)).holds a b from subset_acl) n
    exact fun _ hx => closureOver_mem.mpr (h₁ hx)
  have h₂ := (D.known (D.Z a b)).multipleR
    (show (D.known (D.Z a b)).holds a b from subset_acl) n
  exact fun _ hx => closureOver_mem.mpr (h₂ hx)

end Pairs

end Pythagorean.Faces

