import Pythagorean.StackedSamples

/-!
# Separating the two ultrafilters in a stack

An element of the stacked field can be evaluated in the individual
fields up to equality along the outer ultrafilter. Conversely every
family of elements gives a single stacked element.
-/

noncomputable section

namespace Pythagorean.Faces.Layer

open Set Filter

variable {M X K : Type} [Field K] {P : Ultrafilter M} {Q : M → Ultrafilter X}

theorem represents (P : Ultrafilter X) (x : Values P K) : ∃ f : X → K, sampleMap P f = x :=
  Germ.inductionOn x fun f => ⟨f,rfl⟩

def rep {P : Ultrafilter X} (x : Values P K) := (represents P x).choose

theorem read_rep {P : Ultrafilter X} (x : Values P K) : sampleMap P (rep x) = x :=
  (represents P x).choose_spec

abbrev Whole (P : Ultrafilter M) (Q : M → Ultrafilter X) (K : Type) := Values (stack P Q) K
abbrev Parts (Q : M → Ultrafilter X) (K : Type) := ∀ m, Values (Q m) K

def rows (Q : M → Ultrafilter X) (f : M × X → K) : Parts Q K :=
  fun m => sampleMap (Q m) (f ∘ Prod.mk m)

theorem read_eq {f g : M × X → K} :
    sampleMap (stack P Q) f = sampleMap (stack P Q) g ↔
      ∀ᶠ m in (P : Filter M), rows Q f m = rows Q g m := by
  rw [show sampleMap (stack P Q) f = sampleMap (stack P Q) g ↔
    ∀ᶠ u in (stack P Q : Filter (M × X)), f u = g u from Germ.coe_eq,stack_eventually]
  exact eventually_congr (Eventually.of_forall fun _ => Germ.coe_eq.symm)

def cut (x : Whole P Q K) := rows Q (rep x)

def pack (P : Ultrafilter M) (a : Parts Q K) : Whole P Q K :=
  sampleMap (stack P Q) (fun u => rep (a u.1) u.2)

theorem cut_read (f : M × X → K) :
    ∀ᶠ m in (P : Filter M), cut (sampleMap (stack P Q) f) m = rows Q f m :=
  read_eq.mp (read_rep _)

theorem cut_pack (P : Ultrafilter M) (a : Parts Q K) :
    ∀ᶠ m in (P : Filter M), cut (pack P a) m = a m := by
  filter_upwards [cut_read (P := P) (Q := Q) (fun u => rep (a u.1) u.2)] with m hm
  exact hm.trans (read_rep (a m))

theorem eq_iff {x y : Whole P Q K} : x = y ↔
    ∀ᶠ m in (P : Filter M), cut x m = cut y m := by
  change _ ↔ ∀ᶠ m in (P : Filter M), rows Q (rep x) m = rows Q (rep y) m
  rw [← read_eq,read_rep,read_rep]

theorem pack_cut (x : Whole P Q K) : pack P (cut x) = x := eq_iff.mpr (cut_pack P _)

theorem cut_zero (P : Ultrafilter M) (Q : M → Ultrafilter X) :
    ∀ᶠ m in (P : Filter M), cut (0 : Whole P Q K) m = 0 := by
  filter_upwards [cut_read (P := P) (Q := Q) (0 : M × X → K)] with m hm
  rw [map_zero] at hm
  exact hm.trans (map_zero (sampleMap (Q m)))

theorem cut_nonzero {x : Whole P Q K} (hx : x ≠ 0) :
    ∀ᶠ m in (P : Filter M), cut x m ≠ 0 := by
  apply Ultrafilter.compl_mem_iff_notMem.mpr
  intro h
  apply hx
  apply eq_iff.mpr
  exact (show ∀ᶠ m in (P : Filter M), cut x m = 0 from h).and
    (cut_zero P Q) |>.mono fun _ hh => hh.1.trans hh.2.symm

theorem cut_add (x y : Whole P Q K) :
    ∀ᶠ m in (P : Filter M), cut (x+y) m = cut x m + cut y m := by
  have he : sampleMap (stack P Q) (rep x + rep y) = x+y := by rw [map_add,read_rep,read_rep]
  have ht := cut_read (P := P) (Q := Q) (rep x + rep y)
  rw [he] at ht
  filter_upwards [ht] with m hm
  exact hm.trans (map_add (sampleMap (Q m)) _ _)

theorem cut_mul (x y : Whole P Q K) :
    ∀ᶠ m in (P : Filter M), cut (x*y) m = cut x m * cut y m := by
  have he : sampleMap (stack P Q) (rep x * rep y) = x*y := by rw [map_mul,read_rep,read_rep]
  have ht := cut_read (P := P) (Q := Q) (rep x * rep y)
  rw [he] at ht
  filter_upwards [ht] with m hm
  exact hm.trans (map_mul (sampleMap (Q m)) _ _)

end Pythagorean.Faces.Layer

