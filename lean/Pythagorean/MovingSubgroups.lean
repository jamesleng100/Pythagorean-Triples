import Pythagorean.MassThreshold

/-!
# Realizing a subgroup covered by finitely many moving labels

The size bound is uniform along the chosen ultrafilter. It may
depend on the atom and no numerical bound is asserted here.
-/

noncomputable section

namespace Pythagorean.PrimeScale

open Set Filter Concentration

variable {ι G : Type} [CommGroup G] {P : Ultrafilter ι}

theorem realize_subgroups (H : Subgroup (ι → G))
    (hc : ∀ v ∈ H, ∀ w : ι → G, v =ᶠ[(P : Filter ι)] w → w ∈ H)
    (s : Finset (ι → G)) (hs : ∀ v ∈ H, ∃ w ∈ s, v =ᶠ[(P : Filter ι)] w) :
    ∃ (m : ℕ) (K : ι → Subgroup G),
      (∀ᶠ i in (P : Filter ι), Finite (K i) ∧ Nat.card (K i) ≤ m) ∧
      ∀ v ∈ H, ∀ᶠ i in (P : Filter ι), v i ∈ K i := by
  classical
  let t := s.filter (· ∈ H)
  let r := fun i (w : t) => w.val i
  have hr (w : t) : w.val ∈ H := (Finset.mem_filter.mp w.property).2
  have hh (v) (hv : v ∈ H) : ∀ᶠ i in (P : Filter ι), v i ∈ range (r i) := by
    obtain ⟨w,hw,he⟩ := hs v hv
    filter_upwards [he] with i hi
    exact ⟨⟨w,Finset.mem_filter.mpr ⟨hw,hc v hv w he⟩⟩,hi.symm⟩
  let K := fun i => Subgroup.closure (range (r i))
  refine ⟨t.card,K,?_,fun v hv => (hh v hv).mono fun _ h => Subgroup.subset_closure h⟩
  filter_upwards [hh _ H.one_mem,eventually_all.mpr (fun w : t => hh _ (H.inv_mem (hr w))),
    eventually_all.mpr (fun w : t => eventually_all.mpr (fun z : t =>
      hh _ (H.mul_mem (hr w) (hr z))))] with i ho hi hm
  let A : Subgroup G := {
    carrier := range (r i)
    one_mem' := ho
    inv_mem' := by rintro _ ⟨w,rfl⟩; exact hi w
    mul_mem' := by rintro _ _ ⟨w,rfl⟩ ⟨z,rfl⟩; exact hm w z
  }
  have he : K i ≤ A := (Subgroup.closure_le A).mpr (fun _ h => h)
  let u : t → K i := fun w => ⟨r i w,Subgroup.subset_closure (mem_range_self w)⟩
  have hu : Function.Surjective u := by
    intro x
    obtain ⟨w,hw⟩ := he x.property
    exact ⟨w,Subtype.ext hw⟩
  refine ⟨Finite.of_surjective u hu,?_⟩
  simpa using Nat.card_le_card_of_surjective u hu

theorem Data.moving_atom (d : Data ι G) {v : ι → G} (hv : 0 < d.atom 0 v) :
    ∃ (m : ℕ) (K : ι → Subgroup G),
      (∀ᶠ i in (d.P : Filter ι), Finite (K i) ∧ Nat.card (K i) ≤ m) ∧
      Sparse {p | ¬ ∀ᶠ i in (d.P : Filter ι), d.value p i ∈ K i} := by
  obtain ⟨c,hc,hu,δ,hδ,hs⟩ := d.threshold hv
  obtain ⟨s,hh⟩ := d.shift_cover hc hu.le
  have he (g) (hg : g ∈ d.shifts c) (w) (h : g =ᶠ[(d.P : Filter ι)] w) : w ∈ d.shifts c := by
    intro x
    have h' : g*x =ᶠ[(d.P : Filter ι)] w*x := by
      filter_upwards [h] with i hi
      rw [Pi.mul_apply,Pi.mul_apply,hi]
    rw [← d.atom_congr h' 0]
    exact hg x
  obtain ⟨m,K,hK,ht⟩ := realize_subgroups (d.shifts c) he s hh
  exact ⟨m,K,hK,(d.sparse_shifts hδ hs).mono fun p hp h => hp (ht _ h)⟩

end Pythagorean.PrimeScale

