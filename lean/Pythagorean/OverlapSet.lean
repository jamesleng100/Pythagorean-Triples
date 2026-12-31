import Pythagorean.AbsoluteAtoms

/-!
# Preimages under dilation of a single coordinate
-/

noncomputable section

namespace Pythagorean.Faces

open Finset Function Filter Concentration
open scoped Classical

variable {I : Type} [Fintype I] {C : ℕ}

theorem Thin.indexed {J : Type} (t : Finset J) (A : J → Set (Sample I))
    (h : ∀ j ∈ t, Thin C (A j)) : Thin C {x | ∃ j ∈ t, x ∈ A j} := by
  induction t using Finset.induction_on with
  | empty => simpa using Thin.empty I C
  | @insert j t hj ih =>
    have h' := (h j (mem_insert_self _ _)).union (ih (fun k hk => h k (mem_insert_of_mem hk)))
    apply h'.mono
    rintro x ⟨k,hk,hx⟩
    rcases mem_insert.mp hk with rfl|ht
    · exact .inl hx
    exact .inr ⟨k,ht,hx⟩

namespace SieveBox

variable [DecidableEq I]

def timesAt (i : I) (p : ℕ) (x : Tuple I) := update x i ((p : ℤ)*x i)

def pre (i : I) (A : Set (Sample I)) (p : ℕ) : Set (Sample I) :=
  {u | (u.1,timesAt i p u.2) ∈ A}

def overlaps (i : I) (A : Set (Sample I)) (l n : ℕ) := pre i A l ∩ pre i A n

def collisions (i : I) (A : Set (Sample I)) (s : Finset ℕ) :=
  {x | ∃ l ∈ s, ∃ n ∈ s, l ≠ n ∧ x ∈ overlaps i A l n}

variable {i : I} {A : Set (Sample I)} {s : Finset ℕ}

theorem collisions_thin
    (h : ∀ l ∈ s, ∀ n ∈ s, l < n → Thin C (overlaps i A l n)) :
    Thin C (collisions i A s) := by
  apply Thin.indexed s (fun l => {x | ∃ n ∈ s, l ≠ n ∧ x ∈ overlaps i A l n})
  intro l hl
  apply Thin.indexed s (fun n => {x | l ≠ n ∧ x ∈ overlaps i A l n})
  intro n hn
  rcases lt_trichotomy l n with he|he|he
  · exact (h _ hl _ hn he).mono fun _ hx => hx.2
  · subst n
    exact (Thin.empty I C).mono fun _ hx => (hx.1 rfl).elim
  exact (h _ hn _ hl he).mono fun _ hx => ⟨hx.2.2,hx.2.1⟩

omit [Fintype I] in
theorem hits_bound (i : I) (A : Set (Sample I)) (s : Finset ℕ) (u : Sample I) :
    (∑ p ∈ s, flag (u ∈ pre i A p)) ≤ 1 + s.card * flag (u ∈ collisions i A s) := by
  rw [fiber_card]
  by_cases h : u ∈ collisions i A s
  · rw [flag,if_pos h,mul_one]
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (le_add_of_nonneg_left zero_le_one)
  rw [flag,if_neg h,mul_zero,add_zero,Nat.cast_le_one,card_le_one]
  intro l hl n hn
  obtain ⟨hl',hx⟩ := mem_filter.mp hl
  obtain ⟨hn',hy⟩ := mem_filter.mp hn
  by_contra he
  exact h ⟨l,hl',n,hn',he,hx,hy⟩

theorem divisor_count (i : I) (A : Set (Sample I)) (C N : ℕ) {p : ℕ} (hp : 0 < p) :
    (∑ x ∈ cube I C N, flag ((p:ℤ) ∣ x i) * flag ((N,x) ∈ A)) ≤
      ∑ x ∈ cube I C N, flag ((N,x) ∈ pre i A p) := by
  simp only [flag_mul]
  rw [fiber_card,fiber_card,Nat.cast_le]
  refine le_trans (card_le_card ?_) (card_image_le (f := timesAt i p))
  intro x hx
  obtain ⟨hx,⟨a,ha⟩,hA⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hx
  let y := update x i a
  have he : timesAt i p y = x := by
    rw [timesAt,show y = update x i a from rfl,update_self,← ha,update_idem,update_eq_self]
  refine mem_image.mpr ⟨y,mem_filter.mpr ⟨?_,?_⟩,he⟩
  · apply mem_cube.mpr
    intro j
    by_cases hj : j = i
    · subst j
      have hu := mem_cube.mp hx i
      rw [ha,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ p)] at hu
      rw [show y = update x i a from rfl,update_self]
      exact (le_mul_of_one_le_left (abs_nonneg a) (by omega : (1:ℤ) ≤ p)).trans hu
    simpa only [y,update_of_ne hj] using mem_cube.mp hx j
  change (N,timesAt i p y) ∈ A
  rwa [he]

end SieveBox

end Pythagorean.Faces

