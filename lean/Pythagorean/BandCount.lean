import Pythagorean.FiniteMean

/-!
# Counting and selecting finite sets of points
-/

noncomputable section

namespace Pythagorean.Bands

open Concentration Finset
open scoped Classical

variable {X Y : Type} {s t : Finset X} {p q : X → Prop}

def hits (s : Finset X) (p : X → Prop) : ℝ := (s.filter p).card

theorem hits_eq (s : Finset X) (p : X → Prop) :
    hits s p = ∑ x ∈ s, flag (p x) := by
  rw [hits,← show (∑ _ ∈ s.filter p, (1:ℝ)) = ((s.filter p).card:ℝ) by simp,sum_filter]
  rfl

theorem hits_filter (s : Finset X) (p : X → Prop) [d : DecidablePred p] :
    hits s p = ((s.filter p).card:ℝ) := by
  have he : d = (fun x => Classical.propDecidable (p x)) := Subsingleton.elim _ _
  rw [he]
  rfl

theorem hits_nonneg (s : Finset X) (p : X → Prop) : 0 ≤ hits s p := Nat.cast_nonneg _

theorem hits_size (s : Finset X) (p : X → Prop) : hits s p ≤ s.card :=
  Nat.cast_le.mpr (card_filter_le _ _)

theorem hits_full (h : ∀ x ∈ s, p x) : hits s p = s.card := by
  rw [hits,filter_true_of_mem h]

theorem hits_mono (hst : s ⊆ t) (h : ∀ x ∈ s, p x → q x) :
    hits s p ≤ hits t q :=
  Nat.cast_le.mpr (card_le_card fun x hx => mem_filter.mpr
    ⟨hst (mem_filter.mp hx).1,h x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩)

theorem hits_congr (h : ∀ x ∈ s, p x ↔ q x) : hits s p = hits s q :=
  le_antisymm (hits_mono (Subset.refl _) fun x hx => (h x hx).mp)
    (hits_mono (Subset.refl _) fun x hx => (h x hx).mpr)

theorem hits_add {r : X → Prop} (h : ∀ x ∈ s, p x ↔ q x ∨ r x)
    (hd : ∀ x ∈ s, q x → ¬ r x) : hits s p = hits s q + hits s r := by
  rw [hits_eq,hits_eq,hits_eq,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  by_cases hq : q x
  · simp [flag,h x hx,hq,hd x hx hq]
  simp [flag,h x hx,hq]

theorem hits_diff (h : ∀ x ∈ s, q x → p x) :
    hits s (fun x => p x ∧ ¬q x) = hits s p - hits s q := by
  rw [eq_sub_iff_add_eq]
  symm
  refine hits_add (fun x hx => ?_) (fun _ _ hh => hh.2)
  exact ⟨fun hp => (em (q x)).elim Or.inr (fun hn => Or.inl ⟨hp,hn⟩),
    fun hh => hh.elim And.left (h x hx)⟩

theorem hits_pair (s : Finset X) (p q : X → Prop) :
    hits s (fun x => p x ∨ q x) ≤ hits s p + hits s q := by
  rw [hits_eq,hits_eq,hits_eq,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hp : p x <;> by_cases hq : q x <;> simp [flag,hp,hq]

theorem hits_cover (A : Finset Y) (f : Y → X → Prop)
    (h : ∀ x ∈ s, p x → ∃ y ∈ A, f y x) :
    hits s p ≤ ∑ y ∈ A, hits s (f y) := by
  simp only [hits_eq]
  rw [sum_comm (s := A)]
  refine sum_le_sum fun x hx => ?_
  by_cases hp : p x
  · obtain ⟨y,hy,he⟩ := h x hx hp
    exact le_trans (by simp [flag,hp,he] : flag (p x) ≤ flag (f y x))
      (single_le_sum (f := fun i => flag (f i x)) (fun _ _ => (flag_bounds _).1) hy)
  rw [flag,if_neg hp]
  exact sum_nonneg fun _ _ => (flag_bounds _).1

theorem hits_popular {A : Finset Y} (hA : A.Nonempty) (f : Y → X → Prop)
    {c : ℝ} (hc : ∀ x ∈ s, c ≤ hits A (fun y => f y x)) :
    ∃ y ∈ A, (s.card:ℝ)*c ≤ A.card * hits s (f y) := by
  obtain ⟨y,hy,hm⟩ := exists_max_image A (fun y => hits s (f y)) hA
  refine ⟨y,hy,?_⟩
  have he : (∑ x ∈ s, hits A (fun z => f z x)) = ∑ z ∈ A, hits s (f z) := by
    simp only [hits_eq]
    rw [sum_comm]
  have hh := (sum_le_sum hc).trans (he.trans_le (sum_le_sum hm))
  simpa only [sum_const,nsmul_eq_mul] using hh

end Pythagorean.Bands

