import Pythagorean.BandTransition

/-!
# Seven heavy slots at the lower endpoint
-/

noncomputable section

namespace Pythagorean.Bands

open Gaussian Principal Finset
open scoped Classical

variable {L : Eight → Lattice} {N : ℕ} {E : Finset Lattice}
    {T : Status} {r b δ κ τ : ℝ}

def seven (L : Eight → Lattice) (T : Status) (r : ℝ) (i : Eight) (z : Lattice) :=
  ∀ j, j ≠ i → T r j (inputs L z j)

theorem hits_eight {X : Type} (s : Finset X) (f : Eight → X → Prop)
    {a : ℝ} (h : ∀ i, hits s (f i) ≤ a) :
    hits s (fun x => ∃ i, f i x) ≤ 8*a := by
  refine (hits_cover univ f (fun _ _ hx => ?_)).trans ?_
  · obtain ⟨i,hi⟩ := hx
    exact ⟨i,mem_univ _,hi⟩
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,size_eight]
  norm_num

theorem select_seven (hL : Separate L) (hE : E ⊆ sample L N)
    (hp : τ * scale N ≤ E.card) (hk : 0 ≤ κ) (hk' : 64*κ^2 ≤ τ/4)
    (hl : ∀ i, hits E (fun z => ¬ T b i (inputs L z i)) ≤ τ/32 * scale N)
    (hc : ∀ i, hits (segment N) (fun n => changed T r b i (posNat n)) ≤ κ*((N:ℝ)+1)) :
    ∃ i, τ/16 * scale N ≤ hits E (seven L T r i) := by
  let A := fun i z => ¬ T b i (inputs L z i)
  let F := fun i z => changed T r b i (inputs L z i)
  let D := fun i j z => i ≠ j ∧ F i z ∧ F j z
  have hd (i j) : hits E (D i j) ≤ κ^2 * scale N := by
    by_cases h : i = j
    · have hz : hits E (D i j) = 0 := by simp [hits_eq,Concentration.flag,D,h]
      rw [hz]
      exact mul_nonneg (sq_nonneg _) (scale_pos _).le
    refine (hits_mono (Subset.refl E) (fun _ _ hx => hx.2)).trans
      ((pair_count hL h hE (changed T r b i) (changed T r b j)).trans ?_)
    exact (mul_le_mul (hc i) (hc j) (hits_nonneg _ _) (by positivity)).trans_eq
      (by unfold scale; ring)
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => hits E (seven L T r i)) univ_nonempty
  have hu := hits_eight E A hl
  have hv := hits_eight E (fun i z => ∃ j, D i j z) (fun i => hits_eight E (D i) (hd i))
  have hw := hits_eight E (seven L T r) (fun j => hi j (mem_univ _))
  let P := fun z => ∃ i, A i z
  let Q := fun z => ∃ i j, D i j z
  let S := fun z => ∃ j, seven L T r j z
  have hfull : hits E (fun z => P z ∨ Q z ∨ S z) = E.card := by
    apply hits_full
    intro z _
    by_cases h : P z
    · exact Or.inl h
    have hu' (j) : T b j (inputs L z j) := by
      by_contra hh
      exact h ⟨j,hh⟩
    right
    by_cases hh : Q z
    · exact Or.inl hh
    right
    by_cases hx : ∃ k, F k z
    · obtain ⟨k,hk⟩ := hx
      exact ⟨k,fun j hj => by
        by_contra h'
        exact hh ⟨j,k,hj,⟨hu' j,h'⟩,hk⟩⟩
    exact ⟨i,fun j _ => by
      by_contra h'
      exact hx ⟨j,hu' j,h'⟩⟩
  have hd' := (hits_pair E P (fun z => Q z ∨ S z)).trans
    (add_le_add hu ((hits_pair E Q S).trans (add_le_add hv hw)))
  rw [hfull] at hd'
  refine ⟨i,?_⟩
  linarith only [hd',hp,mul_le_mul_of_nonneg_right hk' (scale_pos N).le]

def RarelyLight (L : Eight → Lattice) (N : ℕ) (T : Status) (ρ : Lattice → ℝ) (ε : ℝ) :=
  ∀ b, 0 ≤ b → ∀ i, hits (sample L N)
    (fun z => ρ z ≤ b ∧ ¬ T b i (inputs L z i)) ≤ ε * scale N

theorem find_seven (hL : Separate L) (hT : Nested T) (hE : E ⊆ sample L N)
    (hδ : 0 < δ) (hbig : δ * scale N ≤ E.card)
    (hk : 0 < κ) (hk' : 64*κ^2 ≤ τ/4) (hk'' : 64*τ ≤ δ*κ)
    (hτ : 0 < τ) (hτ' : τ ≤ δ/2)
    {ρ : Lattice → ℝ} (hp : ∀ z ∈ E, 0 < ρ z)
    (ha : ∀ b, 0 < b → hits E (fun z => ρ z = b) ≤ τ * scale N)
    (hl : RarelyLight L N T ρ (τ/32)) :
    ∃ (r : ℝ) (i : Eight) (S : Finset Lattice), 0 ≤ r ∧ S ⊆ E ∧
      τ/16 * scale N ≤ S.card ∧ ∀ z ∈ S, r < ρ z ∧ seven L T r i z := by
  have hn := scale_pos N
  obtain ⟨r,b,hr,hrb,hsize,hv⟩ := scales hn hδ (mul_pos hτ hn)
    (by linarith only [mul_le_mul_of_nonneg_right hτ' hn.le]) hp hbig ha
    (volume T N) (volume_bound T N)
  let s := betweenSet E ρ r b
  have hs : s ⊆ E := filter_subset _ _
  have hl' (i) : hits s (fun z => ¬ T b i (inputs L z i)) ≤ τ/32 * scale N :=
    le_trans (hits_mono (hs.trans hE) (fun z hz h => ⟨(mem_filter.mp hz).2.2,h⟩))
      (hl b (hr.trans hrb.le) i)
  have hc := change_bound hT hrb.le hδ (N := N) (κ := κ)
    (by linarith only [hv,mul_le_mul_of_nonneg_right hk'' hn.le])
  obtain ⟨i,hi⟩ := select_seven hL (hs.trans hE) hsize hk.le hk' hl' hc
  rw [hits_filter] at hi
  exact ⟨r,i,s.filter (seven L T r i),hr,(filter_subset _ _).trans hs,hi,
    fun _ hz => ⟨(mem_filter.mp (mem_filter.mp hz).1).2.1,(mem_filter.mp hz).2⟩⟩

end Pythagorean.Bands

