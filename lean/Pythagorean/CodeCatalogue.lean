import Pythagorean.CodeJoining

/-!
# Exact names at a single weighted parameter

The catalogue lists all normalized matches in each order. Membership
is Borel for this concrete list. It agrees simultaneously for all
names with the intrinsic test on almost every fibre.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

scoped instance ordersFinite : Finite Components.Order := by
  refine Finite.of_injective (fun a : Components.Order => (a.i,a.j,a.k)) ?_
  rintro ⟨i,j,k,_,_,_⟩ ⟨i',j',k',_,_,_⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

structure Catalogue (A : System) (P : Ultrafilter Five) where
  read : Components.Order → ℕ → Three A.X → Tuple
  covers : ∀ a, Covers A P a (read a)

theorem catalogue_exists (A : System) (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) :
    Nonempty (Catalogue A P) := by
  choose F hF using names_on_joining A hs hp
  exact ⟨F,hF⟩

namespace Catalogue
variable (F : Catalogue A P)

def available (a : Components.Order) (y : Three A.X) (c : Name) : Prop :=
  ∃ n, Legal (fibre A P y) (states A y) a (F.read a n y) ∧ (F.read a n y).1 = c

theorem measurable (a : Components.Order) (n : ℕ) : Measurable (F.read a n) :=
  ((F.covers a).1 n).mono (A.Q_le P) le_rfl

theorem legal_meas (a : Components.Order) (n : ℕ) :
    MeasurableSet {y | Legal (fibre A P y) (states A y) a (F.read a n y)} :=
  match_meas (fibre A P).measurable (b := states A)
    (fun i => (state A).measurable.comp (view_meas i)) a (F.measurable a n)

theorem available_meas {Y : Type} [MeasurableSpace Y] {u : Y → Three A.X} {c : Y → Name}
    (a : Components.Order) (hu : Measurable u) (hc : Measurable c) :
    MeasurableSet {y | F.available a (u y) (c y)} := by
  unfold available
  exact some_meas fun n => (hu (F.legal_meas a n)).inter
    (measurableSet_eq_fun (((F.measurable a n).comp hu).fst) hc)

theorem sound {a : Components.Order} {y : Three A.X} {c : Name} (h : F.available a y c) :
    Valid (states A y a.i) c ∧ Exact (fibre A P y) a (decode c) := by
  obtain ⟨n,hn,rfl⟩ := h
  exact ⟨hn.1,hn.matched.exact_first⟩

theorem available_iff (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) :
    ∀ᵐ y ∂(A.triple P).law, ∀ a c, F.available a y c ↔
      Valid (states A y a.i) c ∧ Exact (fibre A P y) a (decode c) := by
  filter_upwards [regular_fibre A hs hp,ae_all_iff.mpr (fun a => (F.covers a).2)] with y hy he a c
  refine ⟨F.sound,?_⟩
  rintro ⟨hc,hx⟩
  obtain ⟨t,ht,hm⟩ := legal_of_exact hy hx
  obtain ⟨n,hn⟩ := he a t ht
  exact ⟨n,by rw [hn]; exact ht,by rw [hn]; exact ht.1.unique hc hm⟩

end Catalogue
end Pythagorean.Codes

