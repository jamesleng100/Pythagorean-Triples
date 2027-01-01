import Mathlib

/-!
# A compact base code for one family of tests

The full base need not be countably generated. A function taking
values in a countably generated measurable space uses only countably
many events from the first of two joined sigma-algebras.
-/

noncomputable section

namespace Pythagorean.BaseCode

open Set MeasureTheory MeasurableSpace

variable {X Y G : Type} {U V : MeasurableSpace X} [m : MeasurableSpace Y]
  [g : MeasurableSpace G]

def Supported (U V : MeasurableSpace X) (s : Set X) :=
  ∃ D : Set (Set X), D.Countable ∧ generateFrom D ≤ U ∧ MeasurableSet[generateFrom D ⊔ V] s

theorem event_support {s : Set X} (hs : MeasurableSet[U ⊔ V] s) : Supported U V s := by
  let C := {s : Set X | MeasurableSet[U] s} ∪ {s : Set X | MeasurableSet[V] s}
  have he : generateFrom C = U ⊔ V := by
    unfold C
    rw [← generateFrom_sup_generateFrom,
      @generateFrom_measurableSet X U,@generateFrom_measurableSet X V]
  rw [← he] at hs
  refine generateFrom_induction C (fun E _ => Supported U V E) ?_ ?_ ?_ ?_ s hs
  · rintro E (h|h) _
    · have hl : generateFrom {E} ≤ generateFrom {E} ⊔ V := le_sup_left
      refine ⟨{E},countable_singleton _,generateFrom_le ?_,hl _ (measurableSet_generateFrom (by simp))⟩
      rintro _ (rfl : _ = E)
      exact h
    have hr : V ≤ generateFrom ∅ ⊔ V := le_sup_right
    exact ⟨∅,countable_empty,by simp,hr _ h⟩
  · exact ⟨∅,countable_empty,by simp,by simp⟩
  · rintro E _ ⟨D,hd,hu,hE⟩
    exact ⟨D,hd,hu,hE.compl⟩
  intro E _ hE
  unfold Supported at hE
  choose D hd hu hm using hE
  refine ⟨⋃ n, D n,countable_iUnion hd,?_,.iUnion fun n => ?_⟩
  · rw [← iSup_generateFrom]
    exact iSup_le hu
  have h : generateFrom (D n) ⊔ V ≤ generateFrom (⋃ i, D i) ⊔ V :=
    sup_le_sup (generateFrom_mono (subset_iUnion D n)) le_rfl
  exact h _ (hm n)

theorem support [CountablyGenerated Y] {f : X → Y} (hf : Measurable[U ⊔ V,m] f) :
    ∃ D : Set (Set X), D.Countable ∧ generateFrom D ≤ U ∧ Measurable[generateFrom D ⊔ V,m] f := by
  have hs (n : ℕ) := event_support (hf (measurableSet_natGeneratingSequence n))
  unfold Supported at hs
  choose D hd hu hm using hs
  refine ⟨⋃ n, D n,countable_iUnion hd,?_,?_⟩
  · rw [← iSup_generateFrom]
    exact iSup_le hu
  apply Measurable.of_le_map
  conv_lhs => rw [← generateFrom_natGeneratingSequence Y]
  apply generateFrom_le
  rintro _ ⟨n,rfl⟩
  have h : generateFrom (D n) ⊔ V ≤ generateFrom (⋃ i, D i) ⊔ V :=
    sup_le_sup (generateFrom_mono (subset_iUnion D n)) le_rfl
  exact h _ (hm n)

abbrev Code := ℕ → Bool

theorem code (D : Set (Set X)) (hd : D.Countable) :
    ∃ k : X → Code, Measurable[generateFrom D,inferInstance] k ∧
      generateFrom D ≤ (inferInstance : MeasurableSpace Code).comap k := by
  letI : MeasurableSpace X := generateFrom D
  letI : CountablyGenerated X := ⟨D,hd,rfl⟩
  refine ⟨mapNatBool X,measurable_mapNatBool X,?_⟩
  have he : generateFrom (range (natGeneratingSequence X)) = generateFrom D :=
    generateFrom_natGeneratingSequence X
  conv_lhs => rw [← he]
  apply generateFrom_le
  rintro _ ⟨n,rfl⟩
  have ht : Measurable (fun a : Code => a n) := measurable_pi_apply n
  refine ⟨_,ht (measurableSet_singleton true),?_⟩
  ext x
  simp [mapNatBool]

theorem compact_code [CountablyGenerated Y] {f : X → Y} {z : X → G}
    (hf : Measurable[U ⊔ g.comap z,m] f) :
    ∃ k : X → Code, Measurable[U,inferInstance] k ∧
      Measurable[(inferInstance : MeasurableSpace (Code × G)).comap (fun x => (k x,z x)),m] f := by
  obtain ⟨D,hd,hu,hm⟩ := support hf
  obtain ⟨k,hk,hk'⟩ := code D hd
  let b := fun x => (k x,z x)
  let M := (inferInstance : MeasurableSpace (Code × G)).comap b
  have hb : Measurable[M,inferInstance] b := Measurable.of_comap_le le_rfl
  exact ⟨k,hk.mono hu le_rfl,hm.mono
    (sup_le (hk'.trans (measurable_fst.comp hb).comap_le) (measurable_snd.comp hb).comap_le)
    le_rfl⟩

end Pythagorean.BaseCode

