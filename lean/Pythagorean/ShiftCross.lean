import Pythagorean.ShiftRows

/-!
# The probe geometry for addition on one axis
-/

noncomputable section

namespace Pythagorean.Faces

open Set Function Filter

variable {d s r : ℕ} {X K : Type} [Field K] {η : D →* Kˣ}
    {w : Presentation (Variables d) K η} {Q : Ultrafilter X}
    {R : Changes d X} {b : X → Backdrop d s r} {a t : Shift d X} {i : Fin d}

def testPoint (b : X → Backdrop d s r) (a t : Shift d X) (i : Fin d)
    (j : Fin r) (x : X) : Probe d s :=
  ⟨(b x).N,(b x).x + a x,(b x).z j + t x i,(b x).a⟩

theorem test_separated (hb : Clean R b) (ha : SplitShift R a) (ht : SplitShift R t)
    (j : Fin r) (l : Option (Fin s)) (k : Fin d) (hk : k ≠ i) :
    SeparatedAt R k (Probe.places i l ∘ testPoint b a t i j) := by
  intro x y h
  have he := hb k x y h
  have hv : t x i = t y i := ht k i hk.symm x y h
  cases l with
  | none =>
    refine ⟨congrArg Backdrop.N he,?_⟩
    rintro (_|m) hm
    · change (b x).z j + t x i = (b y).z j + t y i
      rw [he,hv]
    exact (clean_row hb ha j k x y h).2 (some m) hm
  | some l =>
    refine ⟨congrArg Backdrop.N he,?_⟩
    rintro (_|m) hm
    · change (b x).z j + t x i = (b y).z j + t y i
      rw [he,hv]
    change update ((b x).x + a x) i ((b x).a i l) m =
      update ((b y).x + a y) i ((b y).a i l) m
    by_cases hmi : m = i
    · subst m
      rw [update_self,update_self,he]
    rw [update_of_ne hmi,update_of_ne hmi]
    exact (clean_row hb ha j k x y h).2 (some m) hm

theorem shift_cross (hb : Clean R b) (ha : SplitShift R a) (ht : SplitShift R t)
    (h : ∀ x k, k ≠ i → a x k = t x k) (j : Fin r) :
    Cross R i (testPoint b a t i j) (testPoint b t t i j) where
  off := test_separated hb ha ht j
  scale := fun x y h => congrArg Backdrop.N (hb i x y h)
  fixed := by
    intro l k x y he
    change update ((b x).x + a x) i ((b x).a i l) k =
      update ((b y).x + a y) i ((b y).a i l) k
    rw [hb i x y he]
    by_cases hk : k = i
    · subst k
      rw [update_self,update_self]
    have ha' : a x k = a y k := ha i k hk x y he
    rw [update_of_ne hk, update_of_ne hk, Pi.add_apply, Pi.add_apply,ha']
  slide := by
    intro l k x y he
    refine ⟨congrArg Backdrop.N (hb k x y he),?_⟩
    rintro (_|m) hm
    · change (b x).z j + t x i + (b x).a i l - ((b x).x i + t x i) =
        (b y).z j + t y i + (b y).a i l - ((b y).x i + t y i)
      rw [hb k x y he]
      abel
    exact (clean_row hb ht j k x y he).2 (some m) hm
  same _ := rfl
  replace := by
    intro x l
    change update ((b x).x + a x) i ((b x).a i l) =
      update ((b x).x + t x) i ((b x).a i l)
    funext k
    by_cases hk : k = i
    · subst k
      rw [update_self,update_self]
    rw [update_of_ne hk,update_of_ne hk,Pi.add_apply,Pi.add_apply,h x k hk]

theorem test_input (f : w.topList) (j : Fin r) :
    inputs w (Probe.main ∘ testPoint b a t i j) f = inputs w (raw b a) f :=
  funext fun _ => row_top f _ _ _ _

end Pythagorean.Faces

