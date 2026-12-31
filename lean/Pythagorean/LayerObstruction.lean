import Pythagorean.LayerLine
import Pythagorean.UniformLayers
import Pythagorean.SignedSystem

/-!
# The Frobenius obstruction for a sequence of unsigned lines

All reversals take place on the stack before bounding the degree in
an individual layer. This order avoids interchanging a bound on the
degree of one entry with a bound on total degree.
-/

noncomputable section

namespace Pythagorean.Faces.Layer

open Set Filter

variable {X K : Type} [Field K] {P : Ultrafilter ℕ} {Q : ℕ → Ultrafilter X}
    {F : Fields Q K} {Z : ∀ m, Axis → Set (Values (Q m) K)} {r : ℕ}

theorem moving_rank (hl : ∀ m, UnsignedLine (F m) r (Z m))
    {a : ℕ → Axis} (ha : ∀ m, a m ≠ 0) :
    (geom (field P F)).eRk (line P Z a) = r := by
  have he : (line P Z a).encard ≤ r :=
    gather_size (Eventually.of_forall fun m => (hl m).size _)
  exact le_antisymm (((geom _).eRk_le_encard _).trans he)
    (gather_rank (Eventually.of_forall fun m => (hl m).rank (ha m)))

theorem moving_reversal (hl : ∀ m, UnsignedLine (F m) r (Z m))
    (hd : ∀ a b, line P Z (a+b) ⊆ acl (field P F) (line P Z a ∪ line P Z b))
    {a b : ℕ → Axis} (ha : ∀ m, a m ≠ 0) (hb : ∀ m, b m ≠ 0)
    (h : line P Z b ⊆ acl (field P F) (line P Z a)) :
    gather P (fun m => signedLine (Z m) (a m)) ⊆ acl (field P F) (line P Z b) := by
  have hf : (line P Z b).Finite :=
    finite_of_encard_le_coe (gather_size (Eventually.of_forall fun m => (hl m).size _))
  have he := reverse_span hf h
    ((moving_rank hl ha).le.trans (moving_rank hl hb).ge)
  simp only [signedLine,gather_union]
  exact union_subset he ((line_sign (Eventually.of_forall hl) hd a).trans (acl_trans he))

theorem obstruction (p : ℕ) [Fact p.Prime] [∀ m, CharP (Values (Q m) K) p]
    [∀ m, IsAlgClosed (Values (Q m) K)] [∀ m, IsAlgClosed (F m)]
    (hp : (P : Filter ℕ) ≤ atTop) (hr : 0 < r)
    (hl : ∀ m, UnsignedLine (F m) r (Z m))
    (hd : ∀ a b, line P Z (a+b) ⊆ acl (field P F) (line P Z a ∪ line P Z b))
    {u : Axis} (hu : u ≠ 0)
    {a b : ℕ → ℕ} (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hc : ∀ m, ¬ p ∣ a m) (hm : ∀ m, p^m ∣ b m)
    (h : line P Z (fun m => b m • u) ⊆ acl (field P F) (line P Z (fun m => a m • u))) :
    False := by
  have he := moving_reversal hl hd
    (a := fun m => a m • u) (b := fun m => b m • u)
    (fun m => AxisSystem.multiple_ne hu (ha m)) (fun m => AxisSystem.multiple_ne hu (hb m)) h
  obtain ⟨C,hC⟩ := uniform_delay (F := F) (I := Axis × Axis) p hp
    (fun m i => Z m i.1 ∪ Z m i.2) (fun m i => Z m (i.1+i.2))
    (fun i => by
      rw [gather_union]
      exact hd (fun m => (i m).1) (fun m => (i m).2))
  obtain ⟨j,hj⟩ := uniform_delay (F := F) (I := Unit) p hp
    (fun m _ => Z m (b m • u)) (fun m _ => signedLine (Z m) (a m • u)) (fun _ => he)
  obtain ⟨m,h₁,h₂,h₃⟩ := (hC.and (hj.and ((eventually_gt_atTop (C+C+j)).filter_mono hp))).exists
  exact (hl m).obstruction hr (fun x y => h₁ (x,y)) hu (ha m) (hc m) (hb m)
    (hm m) h₃ (h₂ ())

end Pythagorean.Faces.Layer

