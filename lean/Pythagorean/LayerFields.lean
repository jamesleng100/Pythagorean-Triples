import Pythagorean.SampleLayers

/-!
# Subfields given by membership on almost every layer
-/

noncomputable section

namespace Pythagorean.Faces.Layer

open Set Filter

variable {M X K : Type} [Field K] {P : Ultrafilter M} {Q : M → Ultrafilter X}

abbrev Fields (Q : M → Ultrafilter X) (K : Type) [Field K] :=
  ∀ m, Subfield (Values (Q m) K)

theorem cut_one (P : Ultrafilter M) (Q : M → Ultrafilter X) :
    ∀ᶠ m in (P : Filter M), cut (1 : Whole P Q K) m = 1 := by
  filter_upwards [cut_read (P := P) (Q := Q) (1 : M × X → K)] with m hm
  rw [map_one] at hm
  exact hm.trans (map_one (sampleMap (Q m)))

theorem cut_neg (x : Whole P Q K) :
    ∀ᶠ m in (P : Filter M), cut (-x) m = -cut x m := by
  have ht := cut_read (P := P) (Q := Q) (-rep x)
  rw [map_neg,read_rep] at ht
  exact ht

theorem cut_inv (x : Whole P Q K) :
    ∀ᶠ m in (P : Filter M), cut (x⁻¹) m = (cut x m)⁻¹ := by
  have ht := cut_read (P := P) (Q := Q) ((rep x)⁻¹)
  have he : sampleMap (stack P Q) (rep x)⁻¹ = x⁻¹ := congrArg Inv.inv (read_rep x)
  rw [he] at ht
  exact ht

def field (P : Ultrafilter M) (F : Fields Q K) : Subfield (Whole P Q K) where
  carrier := {x | ∀ᶠ m in (P : Filter M), cut x m ∈ F m}
  zero_mem' := (cut_zero (K := K) P Q).mono fun m h => h.symm ▸ (F m).zero_mem
  one_mem' := (cut_one (K := K) P Q).mono fun m h => h.symm ▸ (F m).one_mem
  neg_mem' := by
    intro x hx
    exact ((cut_neg x).and hx).mono fun m h => h.1.symm ▸ (F m).neg_mem h.2
  inv_mem' := by
    intro x hx
    exact ((cut_inv x).and hx).mono fun m h => h.1.symm ▸ (F m).inv_mem h.2
  add_mem' := by
    intro x y hx hy
    exact ((cut_add x y).and (Eventually.and hx hy)).mono fun m h =>
      h.1.symm ▸ (F m).add_mem h.2.1 h.2.2
  mul_mem' := by
    intro x y hx hy
    exact ((cut_mul x y).and (Eventually.and hx hy)).mono fun m h =>
      h.1.symm ▸ (F m).mul_mem h.2.1 h.2.2

variable {F G : Fields Q K} {x : Whole P Q K}

theorem mem_field : x ∈ field P F ↔ ∀ᶠ m in (P : Filter M), cut x m ∈ F m := Iff.rfl

theorem pack_mem {z : Parts Q K} :
    pack P z ∈ field P F ↔ ∀ᶠ m in (P : Filter M), z m ∈ F m :=
  mem_field.trans (eventually_congr ((cut_pack P z).mono fun _ h => by rw [h]))

theorem field_mono (h : ∀ᶠ m in (P : Filter M), F m ≤ G m) : field P F ≤ field P G :=
  fun _ hx => mem_field.mpr ((h.and (mem_field.mp hx)).mono fun _ hh => hh.1 hh.2)

theorem hull_field {S : Set (Whole P Q K)} {T : ∀ m, Set (Values (Q m) K)}
    (h : ∀ x ∈ S, ∀ᶠ m in (P : Filter M), cut x m ∈ T m) :
    hull (field P F) S ≤ field P (fun m => hull (F m) (T m)) :=
  hull_le (field_mono (Eventually.of_forall fun _ => base_le_hull))
    fun _ hx => mem_field.mpr ((h _ hx).mono fun _ ht => subset_hull ht)

theorem base_stack {S : Set (M × X → K)}
    (h : ∀ f ∈ S, ∀ᶠ m in (P : Filter M), rows Q f m ∈ F m) :
    Generated (stack P Q) S ≤ field P F := by
  apply generated_le
  intro f hf
  exact mem_field.mpr (((cut_read f).and (h f hf)).mono fun _ ht => ht.1.symm ▸ ht.2)

end Pythagorean.Faces.Layer

