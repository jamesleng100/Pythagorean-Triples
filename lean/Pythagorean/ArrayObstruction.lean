import Pythagorean.GatherDilation
import Pythagorean.LayerObstruction

/-!
# Contradiction from simultaneous dilations by congruent integers

The argument is abstract in the construction of the samples. Their
number of axes and the rank of each tuple must both be positive.
-/

noncomputable section

namespace Pythagorean.Faces.Layer

open Set Function Filter

variable {I X K : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Field K]
    {P : Ultrafilter ℕ} {Q : ℕ → Ultrafilter X} {F : Fields Q K} {r : ℕ}
    {Z : ∀ m, Position I → Set (Values (Q m) K)}

theorem array_obstruction (p : ℕ) [Fact p.Prime] [∀ m, CharP (Values (Q m) K) p]
    [∀ m, IsAlgClosed (Values (Q m) K)] [∀ m, IsAlgClosed (F m)]
    (hp : (P : Filter ℕ) ≤ atTop) (hr : 0 < r) (h : ArrayLaw P F r Z)
    {n l : ℕ → ℕ} (hl : ∀ m, 0 < l m) (hn : ∀ m, l m < n m)
    (hc : ∀ m, ¬ p ∣ n m) (hm : ∀ m, l m ≡ n m [MOD p^m])
    (hd : ∀ v, (∀ m, Live (v m)) → entries P Z (ArrayLaw.allAxes v l) ⊆
      acl (field P F) (entries P Z (ArrayLaw.allAxes v n))) : False := by
  let u : Axis := ![1,0,0]
  have hu : u ≠ 0 := fun he => (one_ne_zero : (1:ℤ) ≠ 0) (congrFun he 0)
  let v : ℕ → Position I := fun _ _ => u
  let i : I := Classical.arbitrary I
  have hv (m) : Live (v m) := fun _ => hu
  let a := fun m => n m ^ Fintype.card I
  let b := fun m => n m ^ Fintype.card I - l m ^ Fintype.card I
  have hn' (m) := (hl m).trans (hn m)
  have hs (m) : l m ^ Fintype.card I < n m ^ Fintype.card I :=
    Nat.pow_lt_pow_left (hn m) Fintype.card_pos.ne'
  have ha (m) : 0 < a m := pow_pos (hn' m) _
  have hb (m) : 0 < b m := Nat.sub_pos_of_lt (hs m)
  have hj (m) : ¬ p ∣ a m := fun hf => hc m ((Fact.out : p.Prime).dvd_of_dvd_pow hf)
  have he (m) : p^m ∣ b m :=
    (Nat.modEq_iff_dvd' (hs m).le).mp ((hm m).pow _)
  have ht := h.difference hv hn' hl (fun m => (hn m).le) (hd v hv) i
  exact obstruction (F := F) (Z := fun m => slice (Z m) (v m) i) p hp hr
    (fun m => (h.inner m).axis _ _ ((hv m).away i))
    (h.add v i) hu ha hb hj he ht

end Pythagorean.Faces.Layer

