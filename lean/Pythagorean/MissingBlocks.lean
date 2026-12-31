import Pythagorean.ProbeFamily

/-!
# Functions independent of a block of coordinates

A relation records which pairs of samples can be obtained by changing
only the chosen vector. The formulation also handles a sequence of
samplings, with a relation that keeps the outer index fixed.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Function Filter

variable {d s : ℕ} {X K : Type} [Field K] {η : D →* Kˣ}
  {w : Presentation (Variables d) K η} {Q : Ultrafilter X}

abbrev Changes (d : ℕ) (X : Type) := Fin d → X → X → Prop

def FixedAt {Y : Type} (R : Changes d X) (i : Fin d) (f : X → Y) :=
  ∀ x y, R i x y → f x = f y

def Missing (R : Changes d X) (K : Type) := {f : X → K | ∃ i, FixedAt R i f}

def SeparatedAt (R : Changes d X) (i : Fin d) (u : X → Sample (Variables d)) :=
  ∀ x y, R i x y → (u x).1 = (u y).1 ∧
    ∀ j, j ≠ some i → (u x).2 j = (u y).2 j

omit [Field K] in
theorem omit_row {i : Variables d} {f : Sample (Variables d) → K} (h : Omits i f)
    {u v : Sample (Variables d)} (hn : u.1 = v.1)
    (he : ∀ j, j ≠ i → u.2 j = v.2 j) : f u = f v := by
  obtain ⟨m,x⟩ := u
  obtain ⟨n,y⟩ := v
  change m = n at hn
  subst n
  exact h m x y he

namespace Missing

variable {R : Changes d X} {u : X → Sample (Variables d)} {B : Subfield (Values Q K)}
  {T : Set (Values Q K)}

omit [Field K] in
theorem side {f : Sample (Variables d) → K} {i : Fin d} (hf : Omits (some i) f)
    (h : SeparatedAt R i u) : f ∘ u ∈ Missing R K :=
  ⟨i,fun x y he => omit_row hf (h x y he).1 (h x y he).2⟩

omit [Field K] in
theorem sides {f : Sample (Variables d) → K} (hf : f ∈ Sides d K)
    (h : ∀ i, SeparatedAt R i u) : f ∘ u ∈ Missing R K := by
  obtain ⟨i,hi⟩ := hf
  exact side hi (h i)

theorem top {i : Fin d} (f : w.topList)
    (hn : FixedAt R i (fun x => (u x).1))
    (hx : ∀ j, FixedAt R i (fun x => (u x).2 (some j))) :
    inputs w u f ∈ Missing R K := by
  refine ⟨i,?_⟩
  intro x y he
  change f.val (u x) = f.val (u y)
  apply omit_row (w.top_omits f.property) (hn x y he)
  rintro (_|j) hj
  · exact (hj rfl).elim
  exact hx j x y he

theorem output (hB : Generated Q (Missing R K) ≤ B)
    (he : ∀ᶠ x in (Q : Filter X), u x ∈ w.E) (h : ∀ i, SeparatedAt R i u)
    (ht : ∀ f : w.topList, sampleMap Q (inputs w u f) ∈ acl B T) :
    sampleMap Q (sumValue η ∘ u) ∈ acl B T :=
  w.output_over he ht fun _ _ hf => mem_acl_base (hB (mem_generated Q (sides hf h)))

end Missing

end Pythagorean.Faces

