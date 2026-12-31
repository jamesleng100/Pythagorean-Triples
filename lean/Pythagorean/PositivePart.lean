import Pythagorean.ArithRelation

/-!
# Fixing finite-valued corrections on a positive part
-/

noncomputable section

namespace Pythagorean.Commuting

open Set

variable {ι G : Type} {u : ι → Weights} {P : Ultrafilter ι} {E A : Set Param}

theorem pick_label (he : ¬ Rare u P E) (f : Param → G) (hf : (range f).Finite) :
    ∃ g, ¬ Rare u P {p | p ∈ E ∧ f p = g} := by
  by_contra! hn
  have h := Rare.finiteUnion (s := hf.toFinset) (E := fun g => {p | p ∈ E ∧ f p = g})
    (fun g _ => hn g)
  exact he (h.mono fun p hp => mem_iUnion₂.mpr
    ⟨f p,hf.mem_toFinset.mpr ⟨p,rfl⟩,hp,rfl⟩)

theorem fix_pair (he : ¬ Rare u P E) {f : D → G} (hf : (range f).Finite) :
    ∃ a b, ¬ Rare u P {p | p ∈ E ∧ f (legOne p) = a ∧ f (legTwo p) = b} := by
  let g := fun p => (f (legOne p),f (legTwo p))
  have hg : (range g).Finite := (hf.prod hf).subset (by
    rintro _ ⟨p,rfl⟩
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩)
  obtain ⟨⟨a,b⟩,ha⟩ := pick_label he g hg
  exact ⟨a,b,fun h => ha (h.mono fun p hp => ⟨hp.1,Prod.mk.inj hp.2⟩)⟩

theorem fix_unaligned {f : D → G} (hf : (range f).Finite)
    (h : ∀ a b, (¬ Rare u P {p | p ∈ E ∧ f (legOne p) = a ∧ f (legTwo p) = b}) →
      ∀ p ∈ E, f (legOne p) = a → f (legTwo p) = b → p ∈ A) :
    Rare u P (E \ A) := by
  by_contra he
  obtain ⟨a,b,ha⟩ := fix_pair he hf
  have hh : ¬ Rare u P {p | p ∈ E ∧ f (legOne p) = a ∧ f (legTwo p) = b} :=
    fun hr => ha (hr.mono fun _ hp => ⟨hp.1.1,hp.2⟩)
  apply ha
  apply (Rare.empty u P).mono
  exact fun p hp => (hp.1.2 (h a b hh p hp.1.1 hp.2.1 hp.2.2)).elim

end Pythagorean.Commuting

