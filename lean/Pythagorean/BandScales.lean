import Pythagorean.BandCount

/-!
# Two radii from a finite maximum

A single potential selects the lower end. The upper end is the
first radius beyond a prescribed mass threshold. This avoids a
choice of an entire sequence of quantiles.
-/

noncomputable section

namespace Pythagorean.Bands

open Finset
open scoped Classical

variable {X : Type} {E : Finset X} {ρ : X → ℝ} {r a B δ : ℝ}

def betweenSet (E : Finset X) (ρ : X → ℝ) (r b : ℝ) :=
  E.filter fun z => r < ρ z ∧ ρ z ≤ b

def upto (E : Finset X) (ρ : X → ℝ) (b : ℝ) :=
  hits E (fun z => ρ z ≤ b)

theorem between_count {b : ℝ} (h : r ≤ b) :
    ((betweenSet E ρ r b).card:ℝ) = upto E ρ b - upto E ρ r := by
  unfold upto
  rw [← hits_diff (fun _ _ hx => hx.trans h)]
  unfold betweenSet
  rw [← hits_filter]
  exact hits_congr (fun _ _ => by simp only [not_le,and_comm])

theorem upper_cut (ha : 0 < a) (ht : upto E ρ r + a ≤ E.card)
    (hatom : ∀ b, 0 < b → hits E (fun z => ρ z = b) ≤ a) (hr : 0 ≤ r) :
    ∃ b ∈ E.image ρ, r < b ∧ a ≤ ((betweenSet E ρ r b).card:ℝ) ∧
      ((betweenSet E ρ r b).card:ℝ) ≤ 2*a := by
  let s := (E.image ρ).filter (fun b => upto E ρ r + a ≤ upto E ρ b)
  have hp : (0:ℝ) < E.card := lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos (hits_nonneg _ _) ha) ht
  obtain ⟨x,hx,hmax⟩ := exists_max_image E ρ (card_pos.mp (Nat.cast_pos.mp hp))
  have hx' : ρ x ∈ s := mem_filter.mpr ⟨mem_image_of_mem ρ hx,by
    have hm : upto E ρ (ρ x) = E.card := hits_full (p := fun y => ρ y ≤ ρ x) hmax
    rw [hm]
    exact ht⟩
  obtain ⟨b,hb,hmin⟩ := exists_min_image s id ⟨_,hx'⟩
  obtain ⟨hmem,hsize⟩ := mem_filter.mp hb
  have hrb : r < b := by
    by_contra! h
    have hh : upto E ρ b ≤ upto E ρ r :=
      hits_mono (Subset.refl _) fun _ _ he => he.trans h
    linarith
  refine ⟨b,hmem,hrb,?_,?_⟩
  · rw [between_count hrb.le]
    linarith
  let T := E.filter (fun z => ρ z < b)
  have hu : (T.card:ℝ) ≤ upto E ρ r + a := by
    by_cases hn : T.Nonempty
    · obtain ⟨z,hz,hm⟩ := exists_max_image T ρ hn
      obtain ⟨hz',hlt⟩ := mem_filter.mp hz
      have hh : upto E ρ (ρ z) < upto E ρ r + a := lt_of_not_ge
        fun h => hlt.not_ge (hmin _ (mem_filter.mpr ⟨mem_image_of_mem _ hz',h⟩))
      refine le_trans ?_ hh.le
      exact Nat.cast_le.mpr (card_le_card fun w hw =>
        mem_filter.mpr ⟨(mem_filter.mp hw).1,hm w hw⟩)
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    exact add_nonneg (hits_nonneg _ _) ha.le
  have he : upto E ρ b = (T.card:ℝ) + hits E (fun z => ρ z = b) := by
    exact hits_add (q := fun z => ρ z < b)
      (fun _ _ => le_iff_lt_or_eq) (fun _ _ h => h.ne)
  rw [between_count hrb.le]
  linarith only [hu,he,hatom b (hr.trans_lt hrb)]

theorem scales (hB : 0 < B) (hδ : 0 < δ) (ha : 0 < a) (ha' : a ≤ δ*B/2)
    (hp : ∀ z ∈ E, 0 < ρ z) (hE : δ*B ≤ E.card)
    (hatom : ∀ b, 0 < b → hits E (fun z => ρ z = b) ≤ a)
    (Φ : ℝ → ℝ) (hΦ : ∀ t, 0 ≤ Φ t ∧ Φ t ≤ 16*B) :
    ∃ r b : ℝ, 0 ≤ r ∧ r < b ∧ a ≤ ((betweenSet E ρ r b).card:ℝ) ∧
      δ*(Φ b - Φ r) ≤ 64*a := by
  let f := fun t => δ*Φ t - 32*upto E ρ t
  let T := insert 0 (E.image ρ)
  obtain ⟨r,hr,hm⟩ := exists_max_image T f ⟨0,mem_insert_self _ _⟩
  have hr' : 0 ≤ r := by
    rcases mem_insert.mp hr with h|h
    · exact h.ge
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact (hp z hz).le
  have hz : upto E ρ 0 = 0 := by
    unfold upto
    rw [hits_eq]
    exact sum_eq_zero fun z h => by rw [Concentration.flag,if_neg (hp z h).not_ge]
  have hstart := hm 0 (mem_insert_self _ _)
  unfold f at hstart
  rw [hz] at hstart
  have hu : upto E ρ r + a ≤ E.card := by
    linarith only [ha',hstart,mul_nonneg hδ.le (hΦ 0).1,
      mul_le_mul_of_nonneg_left (hΦ r).2 hδ.le,hE]
  obtain ⟨b,hb,hlt,hl,hh⟩ := upper_cut ha hu hatom hr'
  refine ⟨r,b,hr',hlt,hl,?_⟩
  have hend := hm b (mem_insert_of_mem hb)
  unfold f at hend
  rw [between_count hlt.le] at hh
  linarith only [hend,hh]

end Pythagorean.Bands

