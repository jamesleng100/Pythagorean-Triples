import Pythagorean.CrossProbe

/-!
# Inputs and outputs for a separated shift

A row contains the coordinates that are held fixed when the vectors
vary. The last coordinates may differ between two rows used for the
two dilation factors.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter Function

structure Backdrop (d s r : ℕ) where
  N : ℕ
  x : Tuple (Fin d)
  a : Fin d → Fin s → ℤ
  z : Fin r → ℤ

abbrev Shift (d : ℕ) (X : Type) := X → Tuple (Fin d)

variable {d r s : ℕ} {X K : Type} [Field K] {η : D →* Kˣ}
    {w : Presentation (Variables d) K η} {Q : Ultrafilter X}
    {R : Changes d X} {b : X → Backdrop d s r} {a : Shift d X}

def Clean (R : Changes d X) (b : X → Backdrop d s r) := ∀ i, FixedAt R i b

def SplitShift (R : Changes d X) (a : Shift d X) :=
  ∀ i k, k ≠ i → FixedAt R i (fun x => a x k)

def shifted (b : X → Backdrop d s r) (a : Shift d X) (j : Fin r) (x : X) :=
  row (b x).N ((b x).x + a x) ((b x).z j)

def raw (b : X → Backdrop d s r) (a : Shift d X) (x : X) :=
  row (b x).N ((b x).x + a x) 0

def topValues (w : Presentation (Variables d) K η) (Q : Ultrafilter X)
    (b : X → Backdrop d s r) (a : Shift d X) :=
  sampleMap Q ∘ inputs w (raw b a)

def outputValues (η : D →* Kˣ) (Q : Ultrafilter X)
    (b : X → Backdrop d s r) (a : Shift d X) :=
  sampleMap Q ∘ outputs η (shifted b a)

theorem clean_row (hb : Clean R b) (ha : SplitShift R a) (j : Fin r) (i : Fin d) :
    SeparatedAt R i (shifted b a j) := by
  intro x y h
  have he := hb i x y h
  constructor
  · exact congrArg Backdrop.N he
  rintro (_|k) hk
  · exact congrArg (fun t => t.z j) he
  have ht : a x k = a y k := ha i k (fun e => hk (congrArg some e)) x y h
  change (b x).x k + a x k = (b y).x k + a y k
  rw [he,ht]

theorem inputs_shifted (f : w.topList) (j : Fin r) :
    inputs w (shifted b a j) f = inputs w (raw b a) f :=
  funext fun _ => row_top f _ _ _ _

structure RecoverRows (w : Presentation (Variables d) K η) (Q : Ultrafilter X)
    (R : Changes d X) (b : X → Backdrop d s r) (a : Shift d X) : Prop where
  clean : Clean R b
  split : SplitShift R a
  inside : ∀ j, ∀ᶠ x in (Q : Filter X), shifted b a j x ∈ w.E
  freeze : ∀ j, CanFreeze Q (shifted b a j) (Missing R K) (outputs η (shifted b a) '' {j}ᶜ)

namespace RecoverRows

variable (h : RecoverRows w Q R b a) {B : Subfield (Values Q K)}
include h

theorem reverse (hw : Least w) (hr : r = w.topList.ncard)
    (hb : Generated Q (Missing R K) ≤ B) :
    range (topValues w Q b a) ⊆ acl B (range (outputValues η Q b a)) := by
  have he := hw.reverse_outputs ((Fintype.card_fin r).trans hr) h.freeze h.inside
    (fun j _ _ hf => Missing.sides hf (clean_row h.clean h.split j))
    (raw b a) (fun j f => inputs_shifted f j)
  intro x hx
  exact mem_acl.mpr (algebraic_mono (hull_le (hb.trans base_le_hull) subset_hull)
    (mem_acl.mp (he hx)))

theorem output (hb : Generated Q (Missing R K) ≤ B) (j : Fin r) :
    outputValues η Q b a j ∈ acl B (range (topValues w Q b a)) := by
  refine Missing.output hb (h.inside j) (clean_row h.clean h.split j) ?_
  intro f
  rw [inputs_shifted]
  exact subset_acl (mem_range_self f)

end RecoverRows

end Pythagorean.Faces

