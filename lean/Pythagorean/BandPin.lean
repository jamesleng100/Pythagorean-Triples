import Pythagorean.BandHeavy

/-!
# Selecting a common interval for each old heavy input

Count incidences with all possible witnesses in the ordinary interval,
then fix the centre by a second averaging argument. No maximal packing
is needed.
-/

noncomputable section

namespace Pythagorean.Bands

open Gaussian Principal Finset
open scoped Classical

variable {X : Type} {N k : ℕ} {E : Finset X} {r η : ℝ}
    {S : Finset ℝ} {U : D → ℝ}

def portion (k : ℕ) (η : ℝ) := η / ((k:ℝ)+1)

theorem portion_pos (k : ℕ) (h : 0 < η) : 0 < portion k η := by
  unfold portion
  positivity

theorem pin_one (hn : 0 < N) (hs : S.card ≤ k) (v : X → ℝ)
    (hh : ∀ z ∈ E, Heavy U S r N η (v z)) :
    ∃ F : Finset X, F ⊆ E ∧ portion k η * E.card ≤ F.card ∧
      ∀ z ∈ F, ∀ w ∈ F, |v z - v w| ≤ 8*r := by
  let P := fun n z => Within S (4*r) (v z - U (posNat n))
  have he : (segment N).Nonempty := card_pos.mp (by rw [interval_size]; omega)
  obtain ⟨n,_,hpop⟩ := hits_popular he P (s := E)
    (c := η*(↑(2*N:ℕ):ℝ)) (fun z hz => hh z hz)
  rw [interval_size] at hpop
  have hp : η * E.card ≤ hits E (P n) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (↑(2*N:ℕ):ℝ))
    linarith only [hpop]
  let A := insert (0:ℝ) S
  let f := fun a z => |v z - U (posNat n) - a| ≤ 4*r
  obtain ⟨a,_,ha⟩ := exists_max_image A (fun a => hits E (f a)) ⟨0,mem_insert_self _ _⟩
  have hcover : hits E (P n) ≤ ∑ s ∈ A, hits E (f s) := by
    apply hits_cover
    rintro z _ ⟨s,hs',hu⟩
    exact ⟨s,mem_insert_of_mem hs',hu⟩
  have hb := hp.trans (hcover.trans (sum_le_sum ha))
  rw [sum_const,nsmul_eq_mul] at hb
  have hc : (A.card:ℝ) ≤ (k:ℝ)+1 := by
    exact_mod_cast (card_insert_le (0:ℝ) S).trans (Nat.add_le_add_right hs 1)
  refine ⟨E.filter (f a),filter_subset _ _,?_,?_⟩
  · change portion k η * E.card ≤ hits E (f a)
    rw [portion,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (hits _ _)]
    exact hb.trans (mul_le_mul_of_nonneg_right hc (hits_nonneg _ _))
  intro z hz w hw
  obtain ⟨h₁,h₂⟩ := abs_le.mp (mem_filter.mp hz).2
  obtain ⟨h₃,h₄⟩ := abs_le.mp (mem_filter.mp hw).2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem pin_many (hn : 0 < N) (hη : 0 < η)
    {L : Eight → Lattice} {C : Four → ℝ} {B : Finset ℝ} (hB : B.card ≤ k)
    (s : Finset Eight) (E : Finset Lattice)
    (hh : ∀ z ∈ E, ∀ i ∈ s, radiusStatus U C B N η r i (inputs L z i)) :
    ∃ F : Finset Lattice, F ⊆ E ∧ portion (cap k) η ^ s.card * E.card ≤ F.card ∧
      ∀ z ∈ F, ∀ w ∈ F, ∀ i ∈ s, |U (inputs L z i) - U (inputs L w i)| ≤ 8*r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨E,Subset.refl _,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨G,hG,hsize,hg⟩ := ih (fun z hz j hj => hh z hz j (mem_insert_of_mem hj))
    obtain ⟨F,hF,hsize',hf⟩ := pin_one hn (gap_cap C i hB) (fun z => U (inputs L z i))
      (U := U) (η := η) (r := r) (E := G)
      (fun z hz => hh z (hG hz) i (mem_insert_self _ _))
    refine ⟨F,hF.trans hG,?_,?_⟩
    · rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left hsize (portion_pos _ hη).le).trans hsize'
    intro z hz w hw j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hf z hz w hw
    exact hg z (hF hz) w (hF hw) j hj

end Pythagorean.Bands

