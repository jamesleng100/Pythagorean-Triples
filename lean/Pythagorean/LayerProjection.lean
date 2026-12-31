import Pythagorean.LayerTransfer
import Pythagorean.DegreeDescent
import Pythagorean.MixedFields

/-!
# Projecting out a field of auxiliary parameters on a stack

The projections can be chosen separately in each sampled field. Their
product removes the auxiliary field even if no bound is known on the
complexity of its elements in terms of the original inputs.
-/

noncomputable section

namespace Pythagorean.Faces

open Filter Set

namespace Layer

variable {M X K : Type} [Field K] {P : Ultrafilter M} {Q : M → Ultrafilter X}
  {A H F : Fields Q K}

def onParts (P : Ultrafilter M) (φ : ∀ m, Values (Q m) K →+ Values (Q m) K)
    (x : Whole P Q K) : Whole P Q K :=
  pack P (fun m => φ m (cut x m))

theorem map_apply (φ : ∀ m, Values (Q m) K →+ Values (Q m) K) (x : Whole P Q K) :
    ∀ᶠ m in (P : Filter M), cut (onParts P φ x) m = φ m (cut x m) := cut_pack P _

def applyAdd (P : Ultrafilter M) (φ : ∀ m, Values (Q m) K →+ Values (Q m) K) :
    Whole P Q K →+ Whole P Q K where
  toFun := onParts P φ
  map_zero' := by
    apply eq_iff.mpr
    filter_upwards [map_apply φ (0 : Whole P Q K),cut_zero (K := K) P Q] with m hm h
    rw [hm,h,map_zero]
  map_add' := by
    intro x y
    apply eq_iff.mpr
    filter_upwards [map_apply φ (x+y),map_apply φ x,map_apply φ y,cut_add x y,
      cut_add (onParts P φ x) (onParts P φ y)] with m hh hx hy h₁ h₂
    rw [hh,h₁,map_add,h₂,hx,hy]

theorem lift_projects (P : Ultrafilter M) (h : ∀ m, Projects (A m) (H m) (F m)) :
    Projects (field P A) (field P H) (field P F) := by
  intro t ht
  have he (m : M) : ∃ φ : Values (Q m) K →+ Values (Q m) K,
      (cut t m ≠ 0 → φ (cut t m) ≠ 0) ∧
      (∀ a ∈ A m, ∀ z, φ (a*z) = a*φ z) ∧ ∀ y ∈ H m, φ y ∈ F m := by
    by_cases hm : cut t m = 0
    · exact ⟨0,fun hn => (hn hm).elim,fun _ _ _ => by simp,fun _ _ => (F m).zero_mem⟩
    obtain ⟨φ,h₁,h₂,h₃⟩ := h m _ hm
    exact ⟨φ,fun _ => h₁,h₂,h₃⟩
  choose φ hn ha hh using he
  refine ⟨applyAdd P φ,?_,?_,?_⟩
  · intro hz
    change onParts P φ t = 0 at hz
    obtain ⟨m,⟨hm,hg⟩,h₀⟩ := (((cut_nonzero ht).and (map_apply φ t)).and
      (cut_zero (K := K) P Q)).exists
    rw [hz,h₀] at hg
    exact hn m hm hg.symm
  · intro a hx z
    change onParts P φ (a*z) = a * onParts P φ z
    apply eq_iff.mpr
    filter_upwards [mem_field.mp hx,map_apply φ (a*z),map_apply φ z,cut_mul a z,
      cut_mul a (onParts P φ z)] with m hm h₁ h₂ h₃ h₄
    rw [h₁,h₃,ha m _ hm,h₄,h₂]
  intro y hy
  apply mem_field.mpr
  filter_upwards [mem_field.mp hy,map_apply φ y] with m hm hg
  change cut (onParts P φ y) m ∈ F m
  rw [hg]
  exact hh m _ hm

end Layer

variable {E : Type} [Field E] {A H F : Subfield E} {S Y : Set E} {x : E}

theorem Projects.algebraic (h : Projects A H F) (hf : F ≤ A)
    (hs : S ⊆ A) (hy : Y ⊆ H) (hx : x ∈ A)
    (he : x ∈ acl F (S ∪ Y)) : x ∈ acl F S := by
  rw [mem_acl,← hull_comp] at he
  obtain ⟨f,hf',he⟩ := he
  have hb : Bounded (hull (hull F S) Y) x f.natDegree := ⟨f,hf',le_rfl,he⟩
  exact mem_acl.mpr (h.descent base_le_hull (hull_le hf hs) hx
    (hb.enlarge (hull_mono le_rfl hy))).algebraic

end Pythagorean.Faces

