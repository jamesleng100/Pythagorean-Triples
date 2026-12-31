import Pythagorean.SeparateCharacters
import Pythagorean.DefectQuotient
import Pythagorean.Homogenize
import Pythagorean.IntegerCoordinates

/-!
# Limits at the identity in all circle characters

A return sequence may be indexed by any small type with an
ultrafilter. The same finite set will work for all return sequences
and for all characters of the target simultaneously.
-/

noncomputable section

namespace Pythagorean.Bohr

open CompactCharacters Filter Set
open scoped Topology

variable {G H I : Type} [CommGroup G] [CommGroup H]

def AtOne (U : Ultrafilter I) (a : I → D) : Prop :=
  ∀ χ : D →* Torus, Tendsto (fun i => χ (a i)) U (𝓝 1)

def Matches (U : Ultrafilter I) (a : I → G) (b : G) : Prop :=
  ∀ χ : G →* Torus, Tendsto (fun i => χ (a i)) U (𝓝 (χ b))

def Returns (f : D → G) : Prop :=
  ∃ B : Set G, B.Finite ∧ ∀ {J : Type} (U : Ultrafilter J) (a : J → D),
    AtOne U a → ∃ b ∈ B, Matches U (fun i => f (a i)) b

theorem constant_eventually {X : Type} (U : Ultrafilter I) (a : I → X)
    (h : (range a).Finite) : ∃ x, ∀ᶠ i in (U : Filter I), a i = x := by
  have hh : ∀ᶠ i in (U : Filter I), ∃ x ∈ range a, a i = x :=
    Eventually.of_forall fun i => ⟨_,⟨i,rfl⟩,rfl⟩
  obtain ⟨x,_,hx⟩ := (U.eventually_exists_mem_iff h).mp hh
  exact ⟨x,hx⟩

theorem returns_hom (f : D →* G) : Returns f := by
  refine ⟨{1},finite_singleton _,fun U a h => ⟨1,rfl,fun χ => ?_⟩⟩
  rw [map_one]
  exact h (χ.comp f)

theorem returns_finite {f : D → G} (h : (range f).Finite) : Returns f := by
  refine ⟨range f,h,?_⟩
  intro I U a _
  obtain ⟨x,hx⟩ := constant_eventually U (fun i => f (a i))
    (h.subset (fun _ ⟨i,hi⟩ => ⟨_,hi⟩))
  obtain ⟨i,hi⟩ := hx.exists
  refine ⟨x,⟨_,hi⟩,fun χ => tendsto_const_nhds.congr' ?_⟩
  exact hx.mono fun i he => congrArg χ he.symm

variable {f g : D → G}

theorem Returns.mul (hf : Returns f) (hg : Returns g) :
    Returns (fun q => f q * g q) := by
  obtain ⟨B,hB,hb⟩ := hf
  obtain ⟨C,hC,hc⟩ := hg
  refine ⟨Set.image2 (· * ·) B C,hB.image2 _ hC,?_⟩
  intro I U a ha
  obtain ⟨b,hb',ht⟩ := hb U a ha
  obtain ⟨c,hc',hu⟩ := hc U a ha
  refine ⟨_,⟨_,hb',_,hc',rfl⟩,fun χ => ?_⟩
  simp only [map_mul]
  exact (ht χ).mul (hu χ)

theorem Returns.map (hf : Returns f) (π : G →* H) :
    Returns (fun q => π (f q)) := by
  obtain ⟨B,hB,hb⟩ := hf
  refine ⟨π '' B,hB.image _,?_⟩
  intro I U a ha
  obtain ⟨b,hb',ht⟩ := hb U a ha
  exact ⟨_,⟨_,hb',rfl⟩,fun χ => ht (χ.comp π)⟩

theorem Returns.product {J : Type} (s : Finset J) (f : J → D → G)
    (h : ∀ j, Returns (f j)) : Returns (fun q => ∏ j ∈ s, f j q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact returns_hom (1 : D →* G)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

end Pythagorean.Bohr

