import Pythagorean.WidthBound

/-!
# A simultaneous generic sample for every integral linear shift

The finite density statement is kept as an explicit input here.
The ultrafilter used for the finite list can change with the list.
-/

noncomputable section

namespace Pythagorean.Faces

open Filter Set Function

variable {I J : Type} [Fintype I] [Fintype J] {C : ℕ} {A : Set (Sample I)}

def shiftRow (f : Tuple J →+ Tuple I) (x : Sample (I ⊕ J)) : Sample I :=
  (x.1,(x.2 ∘ Sum.inl) + f (x.2 ∘ Sum.inr))

def GridShifts : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (C : ℕ) (A : Set (Sample I)),
    ¬ Thin C A → ∀ L : Finset (Tuple J →+ Tuple I),
    ¬ Thin (C+1) {x | ∀ f ∈ L, shiftRow f x ∈ A}

theorem GridShifts.sample (h : GridShifts) (J : Type) [Fintype J] (ha : ¬ Thin C A) :
    ∃ P : Ultrafilter (Sample (I ⊕ J)), (P : Filter (Sample (I ⊕ J))) ≤ typical (I ⊕ J) (C+1) ∧
      ∀ f : Tuple J →+ Tuple I, ∀ᶠ x in (P : Filter (Sample (I ⊕ J))), shiftRow f x ∈ A := by
  classical
  let L := Finset (Tuple J →+ Tuple I)
  let U := Ultrafilter.of (atTop : Filter L)
  choose Q hq he using fun l : L => generic_sample (h I J C A ha l)
  refine ⟨U.bind Q,?_,?_⟩
  · intro B hb
    exact (show ∀ᶠ l in (U : Filter L), B ∈ Q l from
      Eventually.of_forall fun l => hq l hb)
  intro f
  have hf : ∀ᶠ l in (U : Filter L), {f} ≤ l :=
    (eventually_ge_atTop ({f} : L)).filter_mono (Ultrafilter.of_le _)
  change ∀ᶠ l in (U : Filter L), ∀ᶠ x in (Q l : Filter (Sample (I ⊕ J))), shiftRow f x ∈ A
  filter_upwards [hf] with l hl
  exact (show ∀ᶠ x in (Q l : Filter (Sample (I ⊕ J))), ∀ g ∈ l, shiftRow g x ∈ A from he l).mono
    fun _ hh => hh f (hl (Finset.mem_singleton_self _))

theorem GridShifts.enlarge (h : GridShifts) (J : Type) [Fintype J] (ha : ¬ Thin C A) :
    ¬ Thin (C+1) {x : Sample (I ⊕ J) | (x.1,x.2 ∘ Sum.inl) ∈ A} := by
  obtain ⟨P,hp,he⟩ := GridShifts.sample h J ha
  refine not_thin_of_mem hp ?_
  change ∀ᶠ x in (P : Filter (Sample (I ⊕ J))), (x.1,x.2 ∘ Sum.inl) ∈ A
  simpa only [shiftRow,AddMonoidHom.zero_apply,add_zero] using he 0

end Pythagorean.Faces

