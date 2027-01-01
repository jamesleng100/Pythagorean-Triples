import Pythagorean.BandFibres
import Pythagorean.CubeRemain

/-!
# A free restriction on the distinguished linear form

The finite list of sets may depend on the restriction. The number
of sets and the lower bound are uniform over all restrictions.
-/

noncomputable section

namespace Pythagorean.Bands

open Gaussian Principal Cube Finset Filter DiscreteDual
open scoped Classical

def marked (L : Eight → Lattice) (N : ℕ) (i : Eight) (P : D → Prop) :=
  (sample L N).filter fun z => P (inputs L z i)

def eligible (a : Lattice) (N : ℕ) (P : D → Prop) (z : Lattice) :=
  (0 < dot a z ∧ dot a z ≤ 2*(N:ℤ)) ∧ P (positive (dot a z))

def markedClip (N : ℕ) (P : D → Prop) (χ : D →* Circle) (t : ℤ) :=
  if P (positive t) then clip (2*N) χ t else 0

variable {L : Eight → Lattice} {N : ℕ} {i : Eight} {δ : ℝ}

theorem marked_bound (N : ℕ) (P : D → Prop) (χ : D →* Circle) (t : ℤ) :
    ‖markedClip N P χ t‖ ≤ 1 := by
  unfold markedClip
  split
  · exact clip_bound _ _ _
  simp

theorem masked_window (L : Eight → Lattice) (N : ℕ) (i : Eight) (P : D → Prop)
    (F : (Eight → D) →* D) (hF : ∀ q, F (singleSlot i q) = q) (ω : Ω D) :
    wave (marked L N i P) (fun z => F (inputs L z)) ω =
      window L N (pinned i N (markedClip N P (phase ω)) (component ((phase ω).comp F))) 1 := by
  let χ := (phase ω).comp F
  have hi : component χ i = phase ω := by
    ext q
    simp only [component,χ,MonoidHom.comp_apply,hF]
  rw [wave,marked,sum_filter,sample,sum_filter,window]
  refine sum_congr rfl fun z _ => ?_
  let f := fun j => pinned i N (markedClip N P (phase ω)) (component χ) j (dot (L j) z)
  change _ = (∏ j, f j) * ∏ b, (1:Bool → ℤ → ℂ) b (dot (axes b) z)
  simp only [Pi.one_apply,prod_const_one,mul_one]
  by_cases hp : P (inputs L z i)
  · have he (j) : f j = clip (2*N) (component χ j) (dot (L j) z) := by
      by_cases hj : j = i
      · subst j
        change P (positive (dot (L i) z)) at hp
        simp [f,pinned,markedClip,hi,hp]
      simp [f,pinned,hj]
    simp only [he,if_pos hp]
    by_cases hz : Inside L N z
    · rw [if_pos hz]
      change (χ (inputs L z):ℂ) = _
      rw [tensor]
      exact prod_congr rfl fun j _ => by
        simp only [clip,Nat.cast_mul,Nat.cast_ofNat,if_pos (hz j),inputs]
    rw [if_neg hz]
    obtain ⟨j,hj⟩ := not_forall.mp hz
    exact (prod_eq_zero (mem_univ j) (by
      simp only [clip,Nat.cast_mul,Nat.cast_ofNat,if_neg hj] :
      clip (2*N) (component χ j) (dot (L j) z) = 0)).symm
  simp only [if_neg hp,ite_self]
  change ¬ P (positive (dot (L i) z)) at hp
  exact (prod_eq_zero (mem_univ i) (by simp [f,pinned,markedClip,hp] : f i = 0)).symm

theorem masked_restricted (L : Eight → Lattice) (N : ℕ) (i : Eight)
    (u : Eight → ℤ → Prop) (P : D → Prop) (ω : Ω D) :
    restricted L N i u (markedClip N P (phase ω)) 1 =
    wave ((Cube.region L N i u).filter (eligible (L i) N P))
      (fun z => positive (dot (L i) z)) ω := by
  rw [restricted,wave,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  simp only [Pi.one_apply,prod_const_one,mul_one,markedClip,clip,Nat.cast_mul,
    Nat.cast_ofNat,eligible,value]
  split_ifs <;> simp_all

theorem masked_detect (h : Structure) (hL : Separate L) (ha : Oblique L)
    (hd : 0 < δ) (i : Eight) :
    ∃ (d : ℕ) (α : ℝ), 0 < α ∧ ∀ᶠ N : ℕ in atTop, ∀ P : D → Prop,
      ∃ t : Fin d → Finset Lattice, (∀ r, t r ⊆ Gaussian.box N) ∧
        (∀ r, ∀ z ∈ t r, eligible (L i) N P z) ∧
        ∀ F : (Eight → D) →* D, (∀ q, F (singleSlot i q) = q) → ∀ ω : Ω D,
          δ * scale N ≤ ‖wave (marked L N i P) (fun z => F (inputs L z)) ω‖ →
          ∃ r, α * scale N ≤ ‖wave (t r) (fun z => positive (dot (L i) z)) ω‖ := by
  obtain ⟨d,_,α,_,hα,ht⟩ := h.bounded_pivot hL ha hd i
  refine ⟨d,α,hα,?_⟩
  filter_upwards [ht] with N hn
  intro P
  obtain ⟨u,_,hu⟩ := hn
  refine ⟨fun r => (Cube.region L N i (u r)).filter (eligible (L i) N P),
    fun _ _ hz => (mem_filter.mp (mem_filter.mp hz).1).1,fun _ _ hz => (mem_filter.mp hz).2,?_⟩
  intro F hF ω hh
  rw [masked_window L N i P F hF ω] at hh
  obtain ⟨r,hr⟩ := hu _ 1 _ (marked_bound _ _ _) (by simp) hh
  rw [masked_restricted] at hr
  exact ⟨r,hr⟩

end Pythagorean.Bands

